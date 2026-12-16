# Beurling 检验：代码包

研究笔记：`beurling_test.md`（构造、离散化、定理 4.3、元定理 5.1）。

## 目录
- `code/bcommon.py`：公共函数，包括零点表读取 `zeros(T)`、系数 `coef`、`mobius`。零点表路径已改成相对路径，指向 `../data/`。
- `code/b1_model.py`：连续 Beurling 系统 → 分层离散化 → 计算 S_c、S_P、整数计数误差。用法示例：`python b1_model.py <e> <model> <seed>`，具体参数见文件头部注释。会用到 mpmath。
- `code/b1_ncheck.py`：整数计数 N_c、N_P 的误差检验。
- `code/b2_growth.py`：在"干净 N"处用零点对展开，计算 S/N 随 log N 的增长（REAL / A2 / SLIP 等模型）。
- `data/zeros_T100000.npy`：ζ 在 T ≤ 10⁵ 内的全部零点纵坐标，共 138069 个，用 Riemann–Siegel 公式算出，并已与 mpmath 核对。
- `outputs/`：原始运行时的输出（*_out.txt、*_log.txt）和结果数组（*.npz）。

## 环境
Python 3.9，依赖 numpy 和 mpmath（b1_model.py、b1_ncheck.py 需要）。在 `code/` 目录下运行，新生成的 npz 会写到当前目录。
