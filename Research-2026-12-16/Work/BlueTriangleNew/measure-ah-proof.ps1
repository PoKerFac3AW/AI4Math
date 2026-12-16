param(
    [ValidateRange(1, 20)]
    [int]$Runs = 2,
    [string]$LeanRoot = 'C:/AI4Math/Codex研究/work',
    [ValidateSet('AH', 'Triangle')]
    [string]$Target = 'AH',
    [string[]]$Files
)

$ErrorActionPreference = 'Stop'
$lean = Join-Path $LeanRoot 'lean-toolchain/lean-4.36.0-windows/bin/lean.exe'
$packages = Join-Path $LeanRoot 'goldbach-work/lean/.lake/packages'
$previousLeanPath = $env:LEAN_PATH
$scratch = New-Item -ItemType Directory -Path (
    Join-Path ([IO.Path]::GetTempPath()) ("ah-probe-" + [guid]::NewGuid())
)
$baseline = @{ File = 'ImportMathlib.lean'; Checks = 0 }
$samples = if ($Target -eq 'Triangle') {
    $baseline
    @{ File = '../TriangleDec12/TriangleHaarTarget.lean'; Checks = 2 }
    @{ File = '../TriangleDec12/TriangleSelbergIntegral.lean'; Checks = 1 }
    @{ File = '../TriangleDec12/TriangleHaarFar.lean'; Checks = 2 }
    @{ File = 'lane5/RHFar.lean'; Checks = 1 }
    @{ File = 'BlueRHTriangle.lean'; Checks = 5 }
    @{ File = 'BlueHalfCriterion.lean'; Checks = 2 }
    @{ File = 'BluePair.lean'; Checks = 3 }
    @{ File = 'BlueTranslationRank.lean'; Checks = 1 }
} else {
    $baseline
    @{ File = 'BlueHaarAtom.lean'; Checks = 6 }
    @{ File = 'BlueDyadicAH.lean'; Checks = 9 }
    @{ File = 'BlueAHCost.lean'; Checks = 1 }
    @{ File = 'BlueOneColumn.lean'; Checks = 8 }
}

Push-Location $scratch.FullName
try {
    if ($Files) {
        foreach ($requested in $Files) {
            if ($requested -notin ($samples | ForEach-Object { Split-Path -Leaf $_.File })) {
                throw "Unknown file in $Target probe: $requested"
            }
        }
        $samples = @($samples | Where-Object { (Split-Path -Leaf $_.File) -in $Files })
    }
    Set-Content -LiteralPath 'ImportMathlib.lean' -Value 'import Mathlib' -Encoding utf8
    foreach ($sample in $samples | Where-Object { $_.File -ne $baseline.File }) {
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot $sample.File) -Destination .
    }
    $projectPaths = @($scratch.FullName, $PSScriptRoot)
    if ($Target -eq 'Triangle') {
        # Lean takes a module prefix from the first matching directory.
        # Merge the two Conjectures caches in the probe directory.
        foreach ($cache in @('MG1', '../TriangleDec12')) {
            Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$cache/Conjectures") -Destination . -Recurse -Force
        }
        $projectPaths += @('lane3', 'lane5') | ForEach-Object { Join-Path $PSScriptRoot $_ }
    }
    $projectPaths += Join-Path $PSScriptRoot '../TriangleDec12'
    $env:LEAN_PATH = ($projectPaths +
        @(Get-ChildItem -LiteralPath $packages -Directory | ForEach-Object {
            Join-Path $_.FullName '.lake/build/lib/lean'
        })) -join [IO.Path]::PathSeparator

    foreach ($run in 1..$Runs) {
        foreach ($sample in $samples) {
            $file = Split-Path -Leaf $sample.File
            $leanArgs = @('-j2')
            if ($file -eq 'BlueDyadicAH.lean') {
                $leanArgs += @('-o', 'BlueDyadicAH.olean')
            }
            $leanArgs += $file
            $clock = [Diagnostics.Stopwatch]::StartNew()
            $output = @(& $lean @leanArgs 2>&1)
            $code = $LASTEXITCODE
            $clock.Stop()

            $checks = @($output | Where-Object { $_ -match 'depends on axioms:' })
            $unexpected = @($checks | Where-Object {
                $_ -notmatch 'depends on axioms: \[(?:(?:propext|Classical\.choice|Quot\.sound)(?:, )?)*\]$'
            })
            $warnings = @($output | Where-Object { $_ -match '\bwarning:' })
            if ($code -ne 0 -or $warnings.Count -gt 0 -or
                $checks.Count -ne $sample.Checks -or $unexpected.Count -gt 0) {
                throw ("Lean check failed for {0} (exit {1}):`n{2}" -f
                    $file, $code, ($output -join "`n"))
            }
            [pscustomobject]@{
                Run = $run
                File = $file
                Seconds = [math]::Round($clock.Elapsed.TotalSeconds, 2)
                AxiomChecks = $checks.Count
            }
        }
    }
}
finally {
    Pop-Location
    $env:LEAN_PATH = $previousLeanPath
    $probePath = (Resolve-Path -LiteralPath $scratch.FullName).Path
    $tempPath = (Get-Item -LiteralPath ([IO.Path]::GetTempPath())).FullName
    if ($probePath -eq $scratch.FullName -and (Split-Path -Parent $probePath) -eq $tempPath) {
        Remove-Item -LiteralPath $probePath -Recurse
    }
}
