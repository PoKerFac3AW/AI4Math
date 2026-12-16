# 第 49 阶段，比较 AH 与 PCC 并建立覆盖所有配置的有限和分支

日期为 2026-12-13。本阶段从用户提出的“分别假设 AH 与 PCC，比较范围与中间区域”出发。原始 Goldbach 三角和目标仍未闭合，AH 与 PCC 的证明和证伪均未完成。

## 相同统计量下的条件预测

令 u=(γ−γ′)log T/(2π)，固定 M>0，取非负权重 w_M(u)=max(1−|u|/M,0)。零点计入重数，取 T/log²T<γ,γ′≤T。定义 W_M=Σw_M(u)，D_M=Σw_M(u)sin²(2πu)，R_M=D_M/W_M。

AH-Pairs 对固定 M 的每一对给出 u=k/2+O_M(R(T))，R(T)→0。因此 D_M/W_M→0。此推论使用有限支撑内的一致误差。这里的 R(T) 是 AH 误差函数，与统计量 R_M 区别。

若假定适用于该局部窗口及连续紧支撑检验函数的完整 PCC，则对角线与非对角线贡献给出

A_M=1+∫[-M,M] w_M(u)[1−(sin(πu)/(πu))²]du，

B_M=∫[-M,M] w_M(u)sin²(2πu)[1−(sin(πu)/(πu))²]du，

R_M→B_M/A_M>0。

sinc 在零点取连续延拓值 1。正性来自被积函数在一个避开离散零点的小区间严格为正。该 PCC 连接是纸面条件推导，尚未在 Lean 形式化。

复合 Simpson 数值积分得到 M=0.5,1,2 时 B_M/A_M 约为 0.03791996、0.13362293、0.27520332。分别采用 2000 与 4000 子区间复算，差值均小于 6e−13。这些值是预测积分的近似，没有经区间算术认证，也没有用于证明真实零点统计。

AH 与 PCC 的预测相分离。逻辑上仍需处理既不满足 AH 又不满足 PCC 的可能性。两个假设不能直接作为穷尽分类。固定 M 的结论也尚未覆盖三角和所需的增长间距窗口。

## 新增 Lean 证明

BlueAHProbe.lean 的 frequency_shift_square_le 对任何有限配置和非负权重证明

(F(t+2)−F(t))² ≤ 4WD。

F(t)=Σw_ij cos(t(x_i−x_j))，W=Σw_ij，D=Σw_ij sin²(x_i−x_j)。证明使用余弦差公式与现有 BlueWeightedOverlap.weighted_square。

periodicity_or_drop 对任意 ε≥0 进一步证明

|F(t+2)−F(t)|≤εW，或 F(2)<(1−ε²/2)W。

分类覆盖所有有限配置。第一支提供近似周期性，第二支提供频率 2 的下降。两支可以重合。它们尚未提供 Goldbach 三角和的目标上界。

Lean 4.36.0 编译 BlueAHProbe.lean 成功。BlueAHProbe.out 列出的两个新增定理只依赖 propext、Classical.choice、Quot.sound，源文件没有 sorry 或 admit。

## 接续的具体缺口

第一支需要定量控制近似周期误差随频率及窗口长度的累积，并估计共振附近对原始有符号三角核的贡献。第二支需要把单个频率的下降扩大到目标所需的频率区间，并控制跨高度求和。频率 2 的单点下降本身不能推出全频带抵消。

Goldston–Suriajaya 定理 5(B)提供另一个明确比较标准，在 RH 下，F(X,T)≪T log X 一致成立于 T≤X≤T^(log T)，可推出其 Goldbach 误差 E(N)≪Nlog²N。固定幂范围的 Montgomery 猜想与这一增长范围之间仍有一致性缺口。

## 文献

- Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh, The Alternative Hypothesis for Zeros of the Riemann Zeta-Function, AH-Pairs 定义 (1.2)–(1.3)，https://arxiv.org/abs/2508.10857 。
- Lagarias–Rodgers, Higher Correlations and the Alternative Hypothesis，半整数格模型与已知有限频带统计的相容性，https://arxiv.org/abs/1905.12123 。
- Goldston–Suriajaya, On an average Goldbach representation formula of Fujii，定理 5，https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf 。
