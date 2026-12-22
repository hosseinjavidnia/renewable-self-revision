# Do rejected deposits predict a shortfall in revisions?

Theorem 6.5 connects the amount each store rejects to the cost of requiring a particular revision rate. The experiment measures both spills and revisions on the same histories. It also computes the cost directly from the possible transactions.

## Run the experiment

From the repository root, use Python 3.11 with the packages in [requirements.txt](../../requirements.txt) and a C++17 compiler available as `c++`. Choose a directory name that does not yet exist.

```sh
python -m core.paired paired-results
```

This command runs both sampling schemes, the separate finite calculations and the correlated-store experiment. It compiles the C++ programs in a temporary directory, uses up to five workers for the sampling and forward calculations, and saves the observations and tables inside the new directory. Keep Python assertions enabled for the numerical checks.

To run the small Python tests separately, use `python -m unittest core.paired.test_paired`. The full experiment also compares the two forward calculations with direct enumeration of 52 small cases.

## How to read the measurements

Each store starts full with $B$ packets. At every step the system must meet each withdrawal locally and retain at least $B$ packets in total. A deposit offered at a full store counts as a rejection. A history enters the paired measurement if it passes the stock tests through step $n$, regardless of the number of revisions.

In the main experiment the four equally likely offers are a withdrawal or deposit at either store. Rule A counts withdrawals. Rule B counts withdrawals at the first store and deposits at the second, even when the deposit spills. Rule C flips each decision of A independently with probability one quarter. These three measurements share each physical path.

The target revision rate is one half. For each history, let $U$ be the two cumulative rejection counts and $k$ the observed number of revisions. The columns `p` and `d` average the two quantities

$$
p = W^\top B U/n, \qquad d = B(1/2-k/n).
$$

For each rule, $W=S^+ C$ uses the covariance $S$ of the two offered net debits and their cross covariance $C$ with the binary revision indicator. The independent calibration uses $2^{26}$ fair offers. The column `gap` gives the mean of the paired differences $p-d$. At a finite horizon, the remaining stocks affect this difference. The theorem concerns long histories followed by large capacities.

The main comparisons use $n=128 B^2$ and capacities 4, 8, 16, 32 and 64. At each horizon the sample sizes for those capacities are 16,384, 16,384, 8,192, 4,096 and 2,048 respectively. The shorter horizons use $n/B^2=2,8,32$. The conditional sampler weights each possible offer by the probability of staying ready for the remaining steps. It computes these probabilities backwards using only stock transitions. An additional 250,000 ordinary trials at each capacity check the shortest horizon.

The primary intervals use Student critical values with a Bonferroni adjustment for approximate 99% simultaneous coverage of the 45 means across rules, capacities and quantities. The uncertainty of the projection and the gap includes a delta-method contribution from the independent calibration. The chosen resolution for a gap or a near-zero signal is ±0.010. The endpoints of the interval must lie inside that range. Positive signals require a positive lower endpoint. For A and B the accounting identities alone bound the absolute gap with exact weights by $B^2/(2n)$. The separate cost calculation and the correlated offers probe further aspects of the prediction.

## Independent costs and correlated offers

The matrix calculation multiplies each live transition weight by $\exp(t(2J-1))$, averaging over any independent randomness of the revision indicator $J$. Write $f(t)$ for the logarithm of the largest positive eigenvalue. The column `scaled_extra_cost` is $B^2[f(0)-\inf_t f(t)]$. This is an extra cost in log probability at fixed capacity in the long-time limit. The calculation uses no sampled spill amounts. For A the cost calculation uses the limit as the tilt grows without bound. For B symmetry places the minimum at zero tilt. For C the code locates the minimum by a one-dimensional search.

The separate correlated experiment chooses among six equally likely transactions. A withdrawal or a deposit can affect the first store alone, the second alone, or both together. Rule D counts withdrawals at the first store alone, withdrawals at both stores and deposits at the second store alone. Rule E counts either individual withdrawal and deposits at both stores. Summing over the six offers gives weights $(2/3,-1/3)$ and $(0,0)$ respectively. Each capacity from 8 to 64 in successive doublings uses 4,096 conditional histories of length $64B^2$. The eight paired gap intervals have their own approximate 99% simultaneous adjustment. The leading cost can vanish even when the finite extra cost is positive.

## Output files

| Output within the chosen directory | Contents |
| --- | --- |
| `results/primary.csv` | Means, standard errors, intervals, costs and comparisons for the longest horizon |
| `results/all_horizons.csv` | Both samplers and all observation times |
| `results/summary.json` | Sample sizes and counts of comparisons meeting the criteria |
| `results/mean_checks.csv`, `results/direct_counts.csv` | Differences from forward forecasts, in standard errors or binomial standard deviations |
| `results/calibration.json` | Reference offer counts and estimated covariance matrices |
| `results/conditional_*.csv`, `results/fair_*.csv`, `results/sizes_*.csv` | Terminal stocks, spills and revision counts for survivors, with assigned and surviving totals in the sizes tables |
| `checks/finite.csv`, `checks/costs.csv` | Forward expectations and independent costs for A, B and C |
| `correlated/comparison.csv`, `correlated/paired_*.csv` | Paired comparisons and survivor observations for D and E |
| `correlated/forward.csv`, `correlated/prices.csv`, `correlated/survival.csv` | Finite expectations, long-run costs and backward survival calculations for the six-offer model |

The cost calculations include capacity 128 as a matrix-only comparison. The calibration uses NumPy PCG64 with seed 65031201. The C++ samplers seed MT19937-64 with the seed sequence formed from a master seed, capacity and horizon. Ordinary trials, conditional four-offer histories and conditional six-offer histories use master seeds 65031202, 65031203 and 65031204 respectively. Floating-point differences between platforms can change individual sampled paths.
