/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.Basic
public import MathEconLib.FairDivision.Indivisible.Bivalued
public import MathEconLib.FairDivision.Indivisible.Fairness
public import MathEconLib.FairDivision.Indivisible.Incentives
public import MathEconLib.FairDivision.Indivisible.Neutrality
public import MathEconLib.FairDivision.Indivisible.PriorityRule
public import MathEconLib.FairDivision.Indivisible.RoundRobin

/-!
# Fair division of indivisible goods

`Alloc G I` records the owner of every good in a finite set `G`, so allocations are complete and
disjoint by construction. `IsEF` and `IsEF1` state envy-freeness for additive valuations, and
`exists_isEF1` obtains an EF1 allocation from round-robin picking.

For bi-valued valuations the bundle-value preferences connect to `Welfare.IsParetoEfficient`
and to dominant strategies in an `OutcomeGame`. Pareto efficiency does not depend on the two
prices, and two-agent truthful efficient rules have constant quotas. For two agents and four goods
a single rule is truthful, EF1 and efficient at all prices. For two agents and `2 * k` goods such
rules can also be utility neutral exactly when `(k - 1) * p ≤ k * q`.
-/
