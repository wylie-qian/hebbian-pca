# Continuous-time dynamics of online PCA

A Hebbian/anti-Hebbian learning rule can be written as coupled differential equations. The question is whether, starting from almost any valid initial condition, the resulting PCA filter converges to the leading eigenspace of the data covariance.

The Lean modules and research notes cover the geometry of equilibria, dissipation, and convergence. [Model, assumptions, and exact target](GOAL.md) · [Lean module index](HebbianPCA.lean).

The repository is a record of a separate research attempt, not a first-solution claim. [The upstream proof merged under another contributor's account](https://github.com/lefttosolve2/open-math-agents/pull/173689). The paper's convergence to the set of correct equilibria and the board's convergence to one fixed equilibrium are distinct targets.
