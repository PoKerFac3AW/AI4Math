# Goldbach 三角和 · 2026-12-13

首读 Goldbach.pdf。第 2 页为素数目标，第 4 页为 Montgomery 两个充分条件，第 7 页为本次整理的联合判据。所有新推导均未作 Lean 认证。notes 是相关历史文件选编，含两段对话的尝试及所用理论背景，历史文件中的相对链接指向原工作目录。几个 Lean 文件用于查看原有结论，未包含完整 Lean 工程。

## 数据

- data/centers_j.npz 的 j 从 10 到 20。下标 i 对应 N=2^j+i。S_over_X 为原始值除以 X，root 为 P_X*S 除 X，absolute 是各尺度 |g_h| 的和，middle、mid_absolute 分别是中间层带符号和与绝对值和。取值示例见下方。
- prime_summary.csv 为每块极值和误差。prime_scales.csv 按 j,h 保存同一最坏中心的 g_h 和每层自己的极值，prime_checks.csv 为抽查中心。peak_breakdown.csv 中 V、pre_mirror、post_mirror、signed 分别为能量上界、左右分别取绝对值后的平均、作差再取绝对值后的平均、作差后保留符号的平均，后三项均按 2h 归一化。
- zeros_T100000.npy 是工作区 beurling_test/data 同名表的原样副本，138069 个正纵坐标。原项目说明其来源是 Riemann–Siegel 计算并和 mpmath 核对。本轮检查了排序、长度和部分配对公式，未独立认证每个纵坐标或零点完整性。
- montgomery.csv 中每一行 F 是高度 T 以内全部有序对的 Lorentzian 加权和。partial_A_over_L2 是到当前高度的累计值，只有 complete_A=1 的行是完整 A。j=10 到 15 完整，j=16 到 20 截至 8192。
- gap_shells.csv 是高度 (T,2T] 的紧支撑统计。B_signed 为带三角权余弦和除 T，B_mass 将余弦换成 1，B_abs_cos 取余弦绝对值。gap_summary.csv 只累加 active=1 的层，complete=0 指缺高层。T 截到 32768。以上两类计算的 t 指标列名为 log2T。
- joint_filter.csv 的 max_ratio 是第 7 页左侧正偏与阈值之比的已测最大值，covered=1 才覆盖所有 i,t。14 个中间层均缺部分高度。不可据 observed_hit=0 宣称全部通过。

## 复现

从解压目录运行，使用 Python 3.12、NumPy 2.3.5、ReportLab 4.4.9。脚本会重写同名输出。数据已包含，查看时无需重新跑。图表与 LaTeX 也可单独重建。

~~~text
python zeros.py
python primes.py
python breakdown.py
python joint.py
python figures.py
xelatex -interaction=nonstopmode -halt-on-error Goldbach.tex
xelatex -interaction=nonstopmode -halt-on-error Goldbach.tex
~~~

Windows 环境使用 Microsoft YaHei、Times New Roman、XeLaTeX。其他系统可替换 tex 文件中的字体名。完整 F 求和按小批量计算全部零点对，是运行时间最长的部分。数值校验为浮点误差检查，非严格区间认证。

~~~python
import numpy as np
z=np.load("data/centers_20.npz")
i=np.argmax(abs(z["S_over_X"]))
print(2**20+i, z["S_over_X"][i], z["absolute"][i])
~~~

公开文献 https://arxiv.org/abs/2110.14250 ，特别是式 (22) 至 (30)。工作区两段对话为当前聊天及 01a26eed-523d-76a1-83a7-3a7d95e6130b。
