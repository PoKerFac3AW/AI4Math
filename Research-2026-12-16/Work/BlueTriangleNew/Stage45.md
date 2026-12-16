# 第 45 阶段，扩大交叉项覆盖范围并接回互素余因子

## 纸面结果

[全部固定幂次频率壳的交叉项](AllShellMixed.md) 使用两套相互独立的 Vaughan 截断。内层特征和中的自由变量采用光滑 Poisson 求和，消去原来的 Pólya–Vinogradov 损失。令 \(H=K^h\)，固定 \(\delta\le h\le1-\delta\)，\(0<\sigma<\min(\delta/4,1/24)\)。可取
\[
 UV\le K^y,\qquad y=\max(h,1/3,1/2-h)-\sigma.
\]
沿用前序分析输入，得到 \(B(f,f)=B(T,T)+O(K^{1-\kappa})\)。这一步无需 RH。对 \(h\ge1/3\)，自由倍数项直接由 Poisson 压低。对较小 h，混合项需要大筛和小导子估计。

[提高两侧辅助素数下限](RaisedCoprime.md) 取 U=1 并平滑 V，得到真因子和。普通 RH 下用前序 Mellin 估计去掉高次幂，再分公因子大小，恢复两侧互素条件。第 4 节接入第 42 阶段。取 h=δ=0.01，σ=0.002 时，两侧余因子各为 \(O(K^{0.512})\)，剩余盒内同时有 \(de\ll K^{0.986}\)。这些都是支撑限制，仍需证明剩余和的抵消。

## 外部工具的取舍

GitHub 上 [DeepMind 的双线性大筛](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean) 将矩形和双曲区域分开处理。本稿在光滑分离后只需矩形大筛。[Cochrane–Shi 的特征四次矩](https://www.math.ksu.edu/~cochrane/research/xyequvmodm.pdf) 可处理任意起点的区间。尝试用 Hölder 指数 4、4、2 时，在长度都接近平方根的情形仍有瓶颈，正文没有依赖该四次矩。[Pascadi 的分布水平论文](https://arxiv.org/abs/2505.00653) 要求特定的可分解权重，当前没有直接套用其 5/8 指数。

## Lean 核验

用 Lean 4.36.0 和对应 Mathlib。先编译 BlueExact.lean，再编译 BlueAllShells.lean 和 BlueProper.lean。BluePeak.lean 可独立编译。三个新文件的 .out 列出六个定理的公理检查结果。

* BlueAllShells.range_gain 核验导子指数。remove_first 将两个给定的积分估计转成平方项误差界，仍要求这些输入和可积性。
* BlueProper.tail_apply 把第二类系数精确化为负的真因子权重。proper_triangle 证明原始锐三角形分解，显式保留 mixed。
* BluePeak.same_base 核验重合峰的同底素数结论。spacing 核验频率分界。

未把外部库作为已编译依赖。尚需处理剩余平方、固定幂次范围之外的频率、锐截断衔接和分析证明的 Lean 实现。最终验收仍以仅含 RH 前提的原始定理为准。
