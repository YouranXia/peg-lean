# AI4Math · Lean 形式化证明

这里收录两项从理想化物理模型出发的数学研究。每个项目都提供模型定义、定理陈述、Lean 4 源码和复验方法。

## 01　[平行板间自由连接链的最优板距](slit/README.md)

把一条由 $N$ 根等长链段组成的链放在两块平行硬板之间。板距取多大时，链两端的三维距离平方的条件期望最小？

设链段长度为 $b$。当 $N\ge 2$ 时，最优板距集合非空且紧。随着链长增加，任一最优板距 $D_N$ 都满足

$$
D_N \sim \kappa\, b N^{1/4},\qquad
\kappa=\left(\frac{2\pi^2/45}{1/2-4/\pi^2}\right)^{1/4}\approx 1.46698.
$$

[定理与误差界](slit/README.md) · [三维链模型](slit/lean/Chain.lean) · [主定理](slit/lean/OptimalSlit.lean)

## 02　[理想螺旋的最优采样与二次剩余](helix/README.md)

一个周期里有 $p$ 个带编号的位置，只能观测其中 $(p-1)/2$ 个。怎样选取采样位置，才能让错误频率最难在最小二乘拟合中追平真频率？

设 $p\ge 7$ 为素数，$p\equiv 3\pmod{4}$，$Q$ 为非零二次剩余集合。记 $R(S)^2$ 为使某个错误频率追平或胜出所需的最小均方扰动。任意符合要求的采样集 $S$ 都满足

$$
R(S)^2\le R(Q)^2=\frac{p(p-3)-(p+1)\sqrt{p}}{2(p-1)^2}.
$$

等号成立当且仅当 $S$ 是 $Q$ 或 $-Q$ 的平移。保留位置编号时，恰有 $2p$ 个最优采样集。

[模型与等号条件](helix/README.md) · [扰动定义](helix/lean/Helix/Experiment.lean) · [主定理](helix/lean/Helix.lean)

## 复验

两个项目独立构建，均使用 Lean 4.28.0，Mathlib 版本固定在各自的配置文件中。安装 [elan](https://github.com/leanprover/elan) 和 Git 后，进入相应目录，按照项目说明运行复验命令。

| 项目 | 构建目录 | 检查入口 |
| --- | --- | --- |
| 自由连接链 | `slit/lean` | [Slit.optimal_slit](slit/lean/Check.lean) |
| 螺旋采样 | `helix/lean` | [Helix.conjecture_C 与 Helix.signal_design](helix/lean/Check.lean) |

两项工作均使用 AI 辅助完成。Lean 核验的范围是给定模型下的数学命题。将结论用于真实分子还需要独立的实验验证。
