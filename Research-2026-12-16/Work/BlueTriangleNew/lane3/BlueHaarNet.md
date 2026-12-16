# 真实素数计数上的同箱异号配对

## 已证恒等式和统一误差

沿用 BlueCountRH 的 U=log N、X=2^L、h=2^k，M=N、N−h、N−2h，j=M−i。使用真实素数计数 W_t(i)=π(i)−π(i−t)−Σ_{i−t<a≤i}1/log a，Δ(i)=2W_h(i)−W_{2h}(i)，P(i)=log(i)Δ(i)。i≤2X 时置零。若两边同时超过先前的偏差、乘积和可比性门槛，记 z_i=P(i)P(j)，否则 z_i=0。计数在删除单个素数对前计算。非零 z_i 正号对应两边 Δ 都正或都负；负号对应异号。

对 Y=hU，令 b_i=⌊|z_i|/Y⌋，r_i=sgn(z_i)b_i。分箱是按乘积大小，不分别按两个因子大小。

- BlueNet.row_pair 和 exact_pair：同一非零整数箱的相反符号两行 a,b 相加，原始计数乘积之和的绝对值至多 Y；整数票数之和严格为 0。
- tally_histogram：T_h(M)=Σ_i r_i=Σ_b b·(c_b^+−c_b^−)。c_b^+ 数非负行，c_b^- 数负行；b=0 自然不贡献。任意箱内均可将同号组和异号组按个数一一抵消，完全相等的箱整个消失。无须预先保证任何匹配成功率。
- total_cost：记 Q_J=Σ_{k<J}(11T_h(N)+8T_h(N−h)+2T_h(N−2h))。所有 k<J 的 signedBand 之和与 (U/12)Q_J 之差绝对值至多 24 N U²，只要 J≤⌈log₂N⌉、N≥2。证明逐行用 |z_i−Yr_i|≤Y，除去原来的 12h 后可跨尺度合并，不靠项间抵消来支付舍入。
- joint_ticket：在先前 RH_joint 的条件下，真实近对角、短带剔除后的 joint 和 (U/12)Q_J 也只差 O_A(N U²)。这是带总误差的比较，不主张逐行删去近对角后对应的乘积仍同号。
- RH_ticket_exact：原三角和命题严格等价于 RH 下的 |Q_L|≤C N log N，L 取 admissible 并 N≤(2^L)²。Q_L 是整数；计算其分箱仍需比较实数对数。未证明上述全局净票数界。不能由同箱误差、一般 Selberg 方差或有限数值直接推得它。

## 诊断样本，非定理

用 Python 3 直接执行 python check_net.py，输出见 check_net.csv。对 N=262144、524288、1048576、1048577 和满足 log²N<h≤X/2 的全部二幂窗口、三种 M，27 组样本共 3,825,431 个非零票数行，3,679,052 个行可同箱异号配对。逐样本可配行比例 90.248%–98.713%。例 N=1048576、h=1024、M=N，非零 151396 行，可配 136632 行；整数净票为 −32952，不能以配掉大多数行替代控制其余票重。脚本使用双精度，未认证实数取整边界；同一个 N 的不同行及不同尺度并不独立，比例不是全局估计。

## 复验

先核验 BlueHaarMask 及依赖。在对应 Lean 4.36 / Mathlib 工具链配置 LEAN_PATH 后运行 lean -j2 -o BlueHaarNet.olean BlueHaarNet.lean。退出码 0，BlueHaarNet.out 中六个 #print axioms 仅列 propext、Classical.choice、Quot.sound。