# Lean 核验

`lean-toolchain` 锁定 Lean 4.19.0，`lake-manifest.json` 锁定 mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b` 及其依赖。安装 Elan 和 Git 后，在仓库根目录运行。

```sh
lake exe cache get
lake build
lake env lean HebbianPCA/Audit.lean
```

论文有序谱隙原命题见 `HebbianPCA.paper_eigengap_convergence`。它给出全部合法初值的全局存在唯一性与原初值空间几乎处处的集合距离收敛。更强的严格区间单点结论为 `HebbianPCA.strict_principal_limit`，端点为 `HebbianPCA.endpoint_principal_limit`。[GlobalConvergence.lean](GlobalConvergence.lean)

榜单含端点的完整单点结论为 `OMA.S_aist_hebbian_antihebbian_global_stability.main`。在官方文件中只替换导入和证明体，命名空间、辅助定义和主定理类型全部保留。[Official.lean](Official.lean) · [官方原件](../sources/leaderboard-module.lean.txt)

`Audit.lean` 对关键结论及其证明链逐条运行 `#print axioms`。原始榜单文本位于 `sources/` 中，扩展名为 `.txt`。
