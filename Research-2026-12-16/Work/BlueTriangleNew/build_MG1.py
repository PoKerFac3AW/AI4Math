from pathlib import Path
import os,re,subprocess,sys,concurrent.futures,time
base=Path(__file__).resolve().parent
work=Path(sys.argv[1])
src=work/'goldbach-work'/'lean'
lean=work/'lean-toolchain'/'lean-4.36.0-windows'/'bin'/'lean.exe'
modbase='Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.'
target=modbase+'FinalCoreA'
dest=base/'MG1'
dest.mkdir(exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(dest)]+[str(p) for p in (src/'.lake'/'packages').glob('*/.lake/build/lib/lean')])
def path(d,m,e):return d.joinpath(*m.split('.')).with_suffix(e)
dep={}
def scan(m):
    if m in dep: return
    assert m.startswith(modbase)
    s=path(src,m,'.lean').read_text(encoding='utf-8-sig')
    dep[m]=[x for x in re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M) if not x.startswith('Mathlib')]
    for x in dep[m]:scan(x)
scan(target)
log=open(dest/'build.log','a',encoding='utf-8')
def say(*a):
 print(*a,flush=True);print(*a,file=log,flush=True)
say('Found',len(dep),'modules',time.ctime())
def build(m):
    inp=path(src,m,'.lean')
    out=path(dest,m,'.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    if out.exists() and out.stat().st_mtime>max([inp.stat().st_mtime]+[path(dest,x,'.olean').stat().st_mtime for x in dep[m]]):return 0
    with open(dest/(m.split('.')[-1]+'.log'),'wb') as f:
        p=subprocess.run([str(lean),'--tstack=131072','-j2','-o',str(out),str(inp.relative_to(src))],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT)
    return p.returncode
done=set();pending=set(dep);jobs={};failed=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    while jobs or pending:
        for x in sorted(pending):
            if len(jobs)>=2:break
            if set(dep[x])<=done:
                jobs[pool.submit(build,x)]=x;pending.remove(x);say('start',x.split('.')[-1],time.ctime())
        if not jobs:break
        for k in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED).done:
            x=jobs.pop(k)
            ret=k.result()
            (done if not ret else failed).add(x)
            say('done',len(done),'/',len(dep),'exit',ret,x.split('.')[-1],time.ctime())
say('failed',failed,'blocked',len(pending))
sys.exit(0 if target in done else 1)
