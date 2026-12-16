# 原三角和两端的逐点剥离：一次选择，适用整段截距

2026-12-13。普通 RH 下纸面证明，未作 Lean 检验或首创性判断。f=Lambda-1，F 为前缀，非正处为零。记 L=log(2X)，X 足够大，D 在 [1,X/8] 内取二次幂。定义
    C_R(N)=sum_{1<=a<=R} f(a) F(N-a)，D<=R<2D，
    S(N)=sum_{a+b<=N} f(a)f(b)。

## 1. 结论

对任意这样的 D，
    (1/D) sum_{R=D}^{2D-1} max_{X<=N<=2X} |C_R(N)|² << D X L^6。         (1)
所有 N,R 都是整数。更具体地，存在仅由 f(1),...,f(2D) 决定、至少含 D/2 个截点的集合，对其中每个 R 同时有
    max_N |C_R(N)| << sqrt(D X) L³， |F(R)| << sqrt D。                 (2)
取 D 为不超过 X/L² 的最大二次幂。任取一个好 R，整段 X<=N<=2X 上
    S(N)=sum_{a,b>R, a+b<=N} f(a) f(b) + O(X L²)。                   (3)
因为去除部分严格等于 2C_R(N)-F(R)²。另有无需挑选截点的版本
    max_{D<=R<2D, X<=N<=2X} |C_R(N)| << sqrt(D X) L^4。                (4)
故 R<=X/L^4 时任意整数截点均可按目标误差剥离，交集由 RH 的 |F(R)|<<sqrt R L² 支付。

## 2. 先加一个补偿原子，再原样加回

设 U_R(i)=F(i) 1_{1<=i<=R}，u_R(i)=U_R(i)-U_R(i-1)。精确地
    C_R(N)=Q(u_R,f;N)+F(R)F(N-R-1)，
其中 Q(u,v;N)=sum_{a+b<=N}u(a)v(b)。补偿原子在 R+1。取 H 为不小于 X 的最小二次幂，定义
    E(V)=sum_{h=1,2,4,...,H/2} h^(-1) sum_{i=1}^{4X}|V(i)-V(i-h)|²。
若 X 非整数上界取整不影响。由 RH_all_D 与 Cramér，E(F)<< X L³。对 Q 在 N,...,N+h-1 作平均 P_h。逐对计数得
    P_h-P_{2h}=-sum_i (U_R(i)-U_R(i-h))(F(N+2h-1-i)-F(N+h-1-i))/(2h)。
非零项两侧索引均在 1,...,4X。根平均 P_H=((U_R*F)(N+H-1)-(U_R*F)(N-1))/H 由 Cramér 为 O(D)。所以
    max_N |C_R(N)| << D + sqrt(E(U_R) X L³) + |F(R)| sqrt X L²。     (5)
最后一项直接用 RH 逐点前缀界。这是一个对整段 N 有效的确定性上界。

## 3. 截口代价

i<=R 的内部区域，h<=2D 时用 RH_all_D 与 Cramér，成本 O(D log³(4D))；h>2D 时按 sum F²/h 几何求和为 O(D)。i>R 跨截点的精确附加能量至多
    B_R=sum_{h=1,2,4,...} h^(-1) sum_{max(1,R-h+1)<=s<=R} F(s)²
       <=2 sum_{s<=R} F(s)²/(R-s+1)。
故 E(U_R)<< D log³(4D)+B_R。交换非负和，由 Cramér 得
    sum_{D<=R<2D} B_R << D² log(4D)，sum_{D<=R<2D} F(R)² << D²。
对 (5) 平方求平均即得 (1)。

具体选法：计算 B'_R=sum_{s<=R} F(s)²/(R-s+1)，按
    F(R)²+B'_R/log(4D)
从小到大排序，保留靠前的 ceil(D/2) 个。均值 O(D)，这些截点逐个满足 (2)。对全部 R 用 RH 前缀逐点估计得 B_R<<D log^5(4D)，代入 (5) 即得 (4)。

## 4. 与上一节几何结果的关系及可继续缩小的范围

对 X=2^j、D=2^k，若 k 与 j 可比，WarpMax.md 的窗口均方还可将 (5) 中的 E(F) 换成 O(X L² u_j)，内区能量换成 O(D L² u_k)。于是 (2) 对应的上界改善为
    max_N |C_R(N)| << sqrt(D X) L² sqrt(u_j u_k)。
这给出一个按真实能量动态选择 D 的规则。只要 D u_j u_k << X，即可剥离至目标精度。u_j 用全段窗口量定义，截点排序依旧只需小变量数据。这并未推出每个 j 的 u_j 一致有界。

中间区域依旧需要控制真实符号。尤其 (3) 是端点变量 a,b 的限制，与频率截断或零点高度截断不同。此前 OddTrim.md 删除的是分解后各层 p 坐标上的少量系数，不能直接当作原变量的删项。

依据：lane5/GlobalAdd.lean、lane5/TruePersistence.md、PowerTrace.md、DyadicPairTriangle.md。上面 (1) 至 (4) 只需普通 RH 的短区间均方、Cramér 前缀均方与 RH 前缀逐点界，无需对关联猜想。
