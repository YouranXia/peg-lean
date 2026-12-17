# 理想螺旋的最优采样与二次剩余

[返回项目首页](../README.md) · [信号模型](lean/Helix/Experiment.lean) · [主定理](lean/Helix.lean) · [复验入口](lean/Check.lean)

在一个周期的 $p$ 个位置中选取约一半进行观测，希望用这些观测辨认螺旋的频率和旋向。采样位置选得越好，就需要越大的扰动才能使错误频率与真频率打平。这个模型下，**非零二次剩余给出了最优的采样位置**，并且可以完全刻画所有取等情形。

## 采样与扰动

设 $p\ge 7$ 为素数，且 $p\equiv 3\pmod{4}$。位置由有限域 $\mathbb{F}_p$ 的元素编号，采样集为 $S\subseteq\mathbb{F}_p$，其大小为 $m=(p-1)/2$。记 $\omega=\exp(2\pi i/p)$。

假设螺旋轴向、周期和位置编号已知，中心未知。垂直于轴的平面用复平面表示。真信号为

$$
x_j=c+A\omega^{kj},\qquad c,A\in\mathbb{C},\quad |A|=1,\quad k\in\mathbb{F}_p^{\times}.
$$

频率 $k$ 和 $-k$ 对应的两个旋向分别计分。对观测值 $y_j$ 和候选频率 $t$，定义最小二乘残差

$$
L_t(y)=\min_{u,v\in\mathbb{C}}\sum_{j\in S}|y_j-u-v\omega^{tj}|^2.
$$

每个候选频率都可以独立拟合中心和复振幅，拟合振幅的模长不限。若存在不同于 $k$ 的非零频率 $\ell$ 使 $L_\ell(y)\le L_k(y)$，则观测已不足以唯一辨认真频率。允许平局。

在所有符合上述条件的真信号和观测中，定义

$$
R(S)^2=\min\frac{1}{m}\sum_{j\in S}|y_j-x_j|^2.
$$

这个最小值可以达到。它衡量的是最不利情况下导致频率混淆所需的均方扰动。

## 定理

令 $Q$ 为 $\mathbb{F}_p$ 中所有非零平方组成的集合。对每一个大小为 $(p-1)/2$ 的采样集 $S$，都有

$$
R(S)^2\le R(Q)^2=\frac{p(p-3)-(p+1)\sqrt{p}}{2(p-1)^2}.
$$

等号成立当且仅当存在 $d\in\mathbb{F}_p$，使得 $S=d+Q$ 或 $S=d-Q$。等价地，所有最优集合都可写成 $S=d+aQ$，其中 $a$ 非零。保留位置编号时，最优集合恰有 $2p$ 个。

例如，$p=7$ 时，非零平方构成集合 $Q=\{1,2,4\}$。它和 $-Q=\{3,5,6\}$ 各有七个不同的平移，共得到十四个最优采样集。

## 形式证明

| 数学内容 | Lean 声明 |
| --- | --- |
| 信号、候选频率的比较和可行扰动 | [signal、favors、errors](lean/Helix/Experiment.lean) |
| 用有限傅里叶和表示扰动阈值 | [radiusSq](lean/Helix/Model.lean) |
| 证明该阈值是可达到的最小均方扰动 | [errors_spec](lean/Helix/Observations.lean) |
| 最优值及全部取等情形 | [conjecture_C](lean/Helix.lean#L10) |
| 仿射刻画和最优集合计数 | [equality_affine](lean/Helix.lean#L27) · [count_maximizers](lean/Helix.lean#L36) |
| 从最小二乘模型直接表述的完整结论 | [signal_design](lean/Helix.lean#L57) |

## 复验

安装 [elan](https://github.com/leanprover/elan) 和 Git 后，从仓库根目录运行以下命令。

```sh
cd helix/lean
lake update
lake exe cache get
lake --no-cache --wfail build Helix
lake env lean -DwarningAsError=true Check.lean
```

工程固定使用 [Lean 4.28.0](lean/lean-toolchain) 和 [Mathlib 指定提交](lean/lakefile.toml)。[检查文件](lean/Check.lean) 输出五个声明的类型和十八个声明的公理依赖，并对 $p=7$ 和 $p=11$ 验证最优集合数分别为 14 和 22。

形式化及审查使用了 AI 和 [MerLean](https://github.com/MerLeanProver/MerLean)。结论限于这里定义的理想螺旋和最小二乘判别规则。
