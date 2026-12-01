# Lean 核验

`lean-toolchain` 锁定 Lean 4.19.0，`lake-manifest.json` 锁定 mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b` 及其依赖。安装 Elan 和 Git 后，在仓库根目录运行。

```sh
lake exe cache get
lake build
lake env lean HebbianPCA/Audit.lean
```

`PaperSetConvergenceTarget` 声明严格区间内每个合法初值的全局解存在且在非负时间上唯一，并且几乎处处按 Frobenius 乘积距离趋向主平衡集。`LeaderboardPointTarget` 声明含端点的单点收敛目标。`StrictTimescaleSetConvergence` 和 `StrictTimescaleConvergence` 声明严格区间内给定全局解的两种收敛性质。这些目标均为 `Prop`。

`StrictTimescaleConvergence.setConvergence` 证明单点收敛目标蕴含集合距离目标。`principalEquilibria_nonempty` 在协方差正定和谱阈值维数等于 `k` 的条件下构造主平衡点。

`Catalogue.Statement` 按原声明录入榜单的命题和辅助定义。`Catalogue.statement_iff_leaderboardPointTarget` 核验两种 Lean 表达的规格等价性。

已证明的声明还包括矩阵缺陷导数和比较下界，权矩阵的全时 Frobenius 上界，正定可微平方根条件下的势函数导数，非交换矩阵迹的严格耗散，慢时钟变换及缩放逆矩阵的收敛，边界线性化的正方向，以及从给定的能量估计推出有限轨长和点收敛。`Audit.lean` 列出所有公开定理的公理依赖。
