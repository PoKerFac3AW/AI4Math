# 第 40 阶段，非平衡盒与低乘积区域

主线在 EndpointAggregate.md。L=log(2K)，A,B 指辅助素数尺度，K 是中心参数。所有结论按普通 RH 和所引前序分析结果推导，整篇尚未在 Lean 核验。文件中的估计适用于固定 K 的完整光滑盒。

1. UnbalancedTransition.md 给出 AB≲K 及两端留固定幂次间隔时的单盒 KL 界，扩大第 39 阶段的 A,B≈√K。方法是把稀疏侧的同点峰和核的倒数相位一起积分。
2. LowProductAggregate.md 给出统一的加权重叠界。第二节是整片区域求和的关键。它绕开了四点簇筛法。
3. EndpointAggregate.md 继续优化小公因子部分。对 AB≤K/L^4 的整片光滑盒，先对每个盒取绝对值再求和仍为 O(KL)。B≤MK^(−ε) 时该界线放宽到 K/L^3，此加强使用前序加权二阶矩。
4. BlueWeightedOverlap.lean、BlueContinuousOverlap.lean、BlueEndpointBudget.lean 分别核验有限求和、连续积分中的加权 Cauchy、临界层分界及各层合计。对应 .out 为本地 Lean 4.36.0 输出。编译时先编译 BlueWeightedOverlap，再编译 BlueContinuousOverlap。BlueEndpointBudget 可独立编译。依赖 Mathlib。连续积分定理可用于限制到 E 的测度，取 w 为核的模平方，f 为位置核，a 为 log p。
5. 主要前序输入随包附上。引用链以工作目录 work/BlueTriangleNew 为准。纸面论证沿用前序稿的相位、光滑截断和常数约定，尚待独立审查。与上一轮大筛法的 Lean 证明分别保存，此次合计未调用大筛法路线。

后续应优先处理 AB 接近 K 时跨尺度的抵消。单盒界直接相加仍会多一个对数。还需覆盖更高乘积、其余频率及母题衔接。没有完成冻结母题，也没有提交。
