# 单跳：不必假设素数密度均匀

BlueSingle.strip_bound：D_i=keepH X h i。j=M−i，i,j>X，M≤N。两个三元组 (i,i−h,i−2h)、(j,j−h,j−2h) 中只要有一个端点为真素数，并且 |D_iD_j|≤hT，就纳入 strip。若 1≤T、T²≤h、4h≤X、h≤N 且所有 t 的 core 能量 ≤ D N t log²N，则上述整个集合的 |D_iD_j| 之和 ≤ 6(33D+514) N h log N。

方法：令跳点 p=i−d，d=0,h,2h。小 p²<N 的端点直接用个数和截断值。其余端点向前平移 0,…,T−1，p→n。以 G(n) 表示平移后两项 Haar 平方和加 32h log²N，它支配原乘积绝对值。令 W(n) 是 (n−T,n] 上真素数 log 权重和减去实际区间长度，C(n) 是该区间中来自事件的端点数乘 log N。因 p²≥N，C(n)≤2(T+W(n))。故
C(n) min(G(n),hT) ≤ 4T G(n)+h W(n)²。
两个平方项都能用 Selberg 输入求和。这样即使局部极密也不必假设逐区间素数定理。反射 i↔j 处理另三个端点。

BlueSingleAll.RH_single_capped：在 RH 下令 h=2^k、T=2^⌊k/2⌋；取 M=N,N−h,N−2h 三条线，以 11,8,2 乘对应绝对和再除以 12h。N≥2、2·2^J≤X≤N、J≤Nat.clog 2 N 时，k<J 全尺度之和 ≤ K N log²N。剩下的是无跳行及乘积超过上述截断的单跳行。此前双跳定理不要求乘积截断。这里只取完整 Haar 乘积的绝对值，不对窗口内每一对素数拆开取绝对值。

依赖 BlueCrossAll 等前序模块。依次运行 lean -j2 -o BlueSingle.olean BlueSingle.lean 和 lean -j2 -o BlueSingleAll.olean BlueSingleAll.lean。Lean 4.36.0 退出 0，打印仅标准三公理。