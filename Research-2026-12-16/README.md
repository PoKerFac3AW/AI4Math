# AI4Math 与 Goldbach 研究索引 · 2026-12-16

本目录按研究方向整理源码、推导、实验和部分核验记录。相同内容尽量只收一份。历史版本、条件推导和探索稿保留供复查。文件名中的 Verified 等标记沿用原记录，本次归档没有重新编译或核实平台状态。

| 方向 | 阅读入口 |
| --- | --- |
| Linnik 短偶素数判据 | [源码](Work/BlueLinnikCriterion_LocalVerified_20261215/ShortEvenPrimeCriterion.lean) 和 [本地核验与来源](Work/BlueLinnikCriterion_LocalVerified_20261215/VERIFICATION.txt) |
| 中心化三角和 | [第 47 阶段](Work/BlueTriangleNew/Stage47.md)、[第 51 阶段](Work/BlueTriangleNew/Stage51.md)、[强 AH 下的半素数分解](Work/BlueTriangleNew/Stage102.md)。仅使用 RH 的目标仍需证明。 |
| 解析数论实验与复核 | [Gemini](Gemini/) 和 [Relic 研究报告](Relic/reports/) |
| 粗数筛与特征和 | [蓝队研究](Work/BlueDirectSeven/) 和 [Petrow–Young](Work/BlueDirectSeven/PetrowYoung/) |
| Goldbach 有限验证与组合 | [研究脚本与证明](Goldbach/Research/) 和 [导出文件](Goldbach/Outputs/) |
| 其他问题 | [Lean 工作稿](Work/)、[ProofMesh 协作稿](ProofMesh-Relay/) 和 [Goldbach 协作稿](Goldbach-Relay/) |
| 数论笔记 | [PDF](Notes/notes.pdf) 和 [TeX](Notes/notes.tex) |
| 历史记录 | [压缩包内独有的旧稿](History/)，文件名前八位为内容摘要，复用时需恢复 Lean 模块名。 |

## 本地实验恢复

[测试程序与结果](Work/kimina-local-test/) 使用的模型可按以下清单下载。保存为本地文件名后核对 SHA-256。Lean 版本为 4.36.0。工具链、上游依赖库和运行队列未打包。

- [Pythagoras-Prover-4B.q4_k_m.gguf](https://huggingface.co/tinyopsec/Pythagoras-Prover-4B-GGUF/resolve/main/model_q4_k_m.gguf)  `2e2ef65b9c91528ed60cd629c03e70217b5c9c41785b7e3c17f2693866a16023`
- [Kimina-Prover-RL-1.7B.Q4_K_M.gguf](https://huggingface.co/mradermacher/Kimina-Prover-RL-1.7B-GGUF/resolve/main/Kimina-Prover-RL-1.7B.Q4_K_M.gguf)  `b6e1aa7ddde981c06a2eb44b18febeaaba62db41ae557198c4503dbb7f9a723b`

## 历史回执

[回执摘要](Receipts.md) 中 Goldbach 的 Hardy 前缀 Gram 反驳记录为 ACCEPTED，27 分。[对应源码](Goldbach-Relay/completed/L-goldbach-alpoge-li-liu-hardy-prefix-gram__refute__v2.lean)

[Petrow–Young 1518 批次](Work/BlueDirectSeven/PetrowYoung-1518/) 包含同一压缩包中的 114 份 Lean 源文件和 90 份历史日志，保留模块名以便复核。
