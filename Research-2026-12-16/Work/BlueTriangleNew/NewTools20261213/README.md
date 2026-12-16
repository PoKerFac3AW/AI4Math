# 跨领域新工具复核

先看 NewTools.pdf，编辑源文件是 NewTools.tex。新工具指两段聊天转用的跨领域方法，未作首创性认定。主报告的第 2、3 页绕过了 PrimeClock.md 旧笔记的采样步骤，第 4、5 页将窗口能量写为相邻信号的逐级同步。两者都还需要真正的素数或零点估计。没有将 Montgomery 猜想作为假设。

## 如何复现

从解压目录运行。使用 Python 3.12、NumPy 2.3.5、ReportLab 4.4.9、GNU C++ 和 XeLaTeX。Windows 下字体为 Microsoft YaHei 和 Times New Roman。已有全套输出，重跑会覆盖相应 CSV。

    g++ -O3 full_area.cpp -o full_area.exe
    .\full_area.exe
    python tools_test.py
    python plots.py
    xelatex NewTools.tex
    xelatex NewTools.tex

如 NumPy 使用多线程 BLAS，可令 OPENBLAS_NUM_THREADS=1。工具按如下方式分工。

- full_area.cpp 逐个中心直接用二次前缀和计算三角帽与所有三点面积，独立计算原三角和。data/full_area.csv 每行对应一个中心，full_summary.csv 为报告中的分位数。
- tools_test.py 通过小波合并递推面积。data/area_by_scale.csv 是各层读数，area_summary.csv 比较合并前后。两者用的是 f=Lambda-1，无抽样误差。数字均以 X 为单位。peak 是原三角和绝对值最大中心，middle_peak 来自前次镜像分解的中间和最大中心，left 和 center 是固定对照。middle 是用旧尺度阈值标记的子集，不能自动继承旧核的删项定理。
- data/prime_summary.csv 是前次实验选中心的记录。需要从头生成时，将 notes/primes.py 和 notes/zeros.py 复制到解压根目录并运行 python primes.py。zeros.py 在此只作为读取和输出模块导入，不需要运行旧的 Montgomery 全矩阵实验。
- tools_test.py 还用两种算法计算窗口能量。phase_steps.csv 是每次加倍的相关系数和实测能量，phase_summary.csv 是汇总。case=zeta 取实际相位，aligned 保留坐标并强制相位为 1。t 从 6 到 15，j 从 t 至 48 且只保留 log T > log(2X)^(2/3) 的组合。这里 j 只进入相位，完全无需生成到 2^48 的素数。每组均包括 (T,2T] 的全部表内坐标。
- data/zeros_T100000.npy 来自项目 beurling_test/data 原表，含 138069 个零点纵坐标。原项目记录用 Riemann–Siegel 公式计算并与 mpmath 核对。本次未独立认证零点表的精度或完备性。
- notes 下其他文件是早先的推导与源码选编，data 中四份 *Results.txt 为相应的历史实验。部分相对链接依赖原项目。参见 Technical.md 的证明补充。

## 结论

首选真实序列的局部有向面积。直接看各层的带符号和，而不是只看两条序列各自的能量。对零点测相邻窗同步，优先考虑控制正相关和或对数放大率。有限数据的同层抵消并未证明 1/log X 的统一节省。
