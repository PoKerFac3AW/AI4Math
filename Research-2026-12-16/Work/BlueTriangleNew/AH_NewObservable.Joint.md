# 统一余项：同一乘权下拼接 NearBC、分母公因子与 Primitive

固定 AH_ArithmeticDual.FullEquality、AH_NewObservable.NearFull 的共同光滑外延、W、两色和 δ。先固定所有光滑轮廓，再令 T→∞。以下只重排同一和，不将两种 Poisson 顺序重复计数。U×U 内的估计无条件；回代原素数 C_ij 用 NearFull 的高处 RH；只有说 C_ij→1 时使用强 AH。

## 1. 标号和权

令 n=pac k₃k₄、m=ra'c' k₁k₂、G=(n,m)。记 S_T[w] 为 **只在 n≠m 上** 将同一完整 U×U Poisson 积分乘 w 后求和，含正负高度及原归一化。Eδ(T) 是未乘任何新权的全部 n=m 项。对每个选择 λ=(i,j)∈{3,4}×{1,2} 令
    dλ=pac k_i, eλ=ra'c' k_j, gλ=(dλ,eλ), γλ=log(gλ)/L.
注意 1≤gλ|G，不能把二者交换。

选定固定光滑 0≤bλ≤1，支撑于 NearBC (A) 的内部（含两乘积的下限），只依赖普通 log 坐标，**不含 gcd**。再取固定光滑 0≤cλ≤1，支撑于 NearBC.GCD (1) 的内部；除普通坐标外，cλ 只依赖本组 γλ。另取普通 log 坐标的非负光滑分配 ρλ，总和为 1。例如只用一个 λ；或者分别在两组指标中给更小的 k_i,k_j 更大权重，在固定正宽度的 log 过渡区平滑切换。取
    B=1−∏λ(1−bλ),          C=Σλ ρλ cλ,          R=(1−B)(1−C).
因此 0≤R≤1。这里不把不同 gλ 的掩膜直接相乘后交给单组 BC；C 可在不同普通尺度块上选不同 λ，但不在同一标签上擅自选择公因子最大的一组。

令 P 是条件
    min(n,m)/G ≤ T L^(3/2)    或    0<|m−n|/G ≤ √L
的指示。该硬切只依赖 n,m。

## 2. 无重叠的拼接式

逐项有
    1 = B + (1−B)C + R P + R(1−P).                                (J)
第一项可按任意固定次序展开 B=Σλ bλ∏_{μ<λ}(1−bμ)。每项其余乘子是普通 log 光滑权，故 NearBC 适用。第二项按 λ 线性展开，(1−B)ρλ 是普通光滑权，故 NearBC.GCD 逐项适用。在上述两步中 **没有插入 P**，因此对移位作 Poisson 的零频计算不受移动硬边污染。第三项采用 AH_SpectralPrimitiveJoint.md：R 是允许的联合光滑权，P 在逐对 n,m 折叠后才施加。这一步精确弥补 NearBC.GCD 最后一段提及的兼容性问题。得到
    C_ij = Eδ(T) + S_T[R(1−P)] + O_δ(L^−1/2).                      (K)
这里已包括 NearFull 的 O(T^−1/4 L) 及非驻相尾。尖锐的公因子选择、改变外延、或移位筛后再运行 BC 都不由 (J) 授权。

由 FullEquality，Eδ(T)→Eδ=O(δ)。若强 AH 成立，每个固定 δ 上就有 S_T[R(1−P)]→1−Eδ。这只明确了剩余真算术对象，未给其单侧上界。固定 δ 不能将 Eδ 直接设为零。

## 3. 对扩大区的接口

若在不同解析定理下得到新的非零项排除区，且已同时处理进程零频，则：无 gcd 的支撑可并入 bλ；只含本组 γλ 的支撑可在同一 λ 下作光滑并集并入 cλ。交叠时需保证每一片均能乘额外的本组光滑权；用新定理先估超出原定理的部分亦可。只有 jℓ≠0 的估计不能单独作为新掩膜。即使一个平滑分配在所有 λ 上为正，C 也不等于四个 cλ 的并集指示，报告覆盖时须按实际乘权。

参考：AH_NewObservable.NearBC.md、AH_NewObservable.NearBC.GCD.md、AH_SpectralPrimitiveJoint.md、AH_ArithmeticDual.FullEquality.md、AH_NewObservable.NearFull.md。AH_ArithmeticDual.Reciprocity.md 说明另一顺序的相关逆元模式，未重复抵扣。

