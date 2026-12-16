# AI4Math 证明与核验记录

[研究总览](Research-2026-12-16/) · [核验回执](Research-2026-12-16/Receipts.md) · [本地分支证明稿](AI4Math/historical/local-commits/) · [中心化三角和](Research-2026-12-16/Work/BlueTriangleNew/)

这个公开仓库收录 AI4Math 项目的 Lean 源码、研究检查点、历史证明稿和已有核验记录。蓝队早期研究的官方题目是 `L-goldbach-blue-rough-fifth-small-product-switch`。2026-12-10 的官方目录显示整题仍开放。当时的检查点记录了已证明的部分、所用假设和剩余义务。[蓝队检查点](AI4Math/blue-direct-seven/checkpoint-official-three.md)

| 内容 | 入口 |
| --- | --- |
| 蓝队及 Red A 的现行 Lean 研究稿 | [源码](AI4Math/blue-direct-seven/) |
| 两个大小接近的可见素因子所产生的正项估计 | [Lean 证明](AI4Math/blue-direct-seven/RoughFifthBlueTwoVisible.lean) · [独立导入记录](AI4Math/blue-direct-seven/rough-fifth-blue-close-import.log) |
| 蓝队正负项的共同大素因子与最高区间的符号 | [Lean 证明](AI4Math/blue-direct-seven/RoughFifthBlueCommonPrime.lean) · [独立导入记录](AI4Math/blue-direct-seven/rough-fifth-blue-common-prime-import.log) |
| 蓝队素因子批次的精确计数、对数分母误差与整除 N 的特殊列 | [批次计数](AI4Math/blue-direct-seven/RoughFifthBlueRectangleCounts.lean) · [特殊列](AI4Math/blue-direct-seven/RoughFifthBlueExceptionalColumn.lean) · [原盒正列实证](AI4Math/blue-direct-seven/RoughFifthBlueColumnWitness.lean) · [独立导入](AI4Math/blue-direct-seven/rough-fifth-blue-rectangle-import.log) |
| 蓝队外侧两个素数大小接近时的总贡献，以及大素因子一侧的唯一余因子 | [正行总量与官方等价归约](AI4Math/blue-direct-seven/RoughFifthBlueCommonPrime.lean) · [剩余类重建](AI4Math/blue-direct-seven/RoughFifthBlueOuterResidue.lean) · [核验记录](AI4Math/blue-direct-seven/rough-fifth-blue-outer-import.log) |
| Weyl、Petrow–Young 与 Burgess 的本机研究记录 | [Lean 模块与核验日志](AI4Math/blue-direct-seven/proof-live-0506/) |
| ProofMesh 子题及其他独立证明 | [项目源码](AI4Math/project/) · [核验和提交记录](AI4Math/evidence/project/) |
| 早期 Goldbach、Four、有限范围计算与 Lee 路线 | [早期工作区](AI4Math/earlier-work/) |
| 先前 Git 提交、分阶段源码包及 Red A / Blue 导出 | [历史版本](AI4Math/historical/) |
| 本地证明器实验 | [实验代码和输出](AI4Math/prover-experiments/) |

官方裁决请查对应任务的状态回执。Lean 编译记录列出实际核验的引理。历史稿、有限范围结果和条件归约保留当时的适用范围。回执只保存研究所需字段。

## 复现蓝队核验

使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从配置好这两项依赖的 Lake 项目运行下列命令，把脚本路径换成本仓库的实际路径。脚本在临时目录编译所选模块的本地依赖。

```sh
lake env python /path/to/AI4Math/AI4Math/blue-direct-seven/verify.py RoughFifthBlueOuterResidue RoughFifthBlueExceptionalColumn RoughFifthBlueColumnWitness
```

## 参考代码

蓝队使用的 Goldbach 参考模块取自 `95b327d42a5fd2fde1c70fb682a54cbf5703e097`。PaperLib 使用 `49b5d41e2a5d1ccbb67c171160a8a5edeb37b275`，TauCeti 使用 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`。随源码保留相应许可证。[Goldbach](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/95b327d42a5fd2fde1c70fb682a54cbf5703e097) · [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275) · [本机 Anthropic formal-math 版本](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) · [本机 OpenAI math 版本](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68)

[2026-12-16 研究索引及新增证明稿](Research-2026-12-16/README.md)
