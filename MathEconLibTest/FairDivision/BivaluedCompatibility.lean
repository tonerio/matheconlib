/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

import MathEconLib.FairDivision

/-!
# API pins for bi-valued allocation and incentives

Compile-time checks of the public statements on bi-valued valuations, imported through the
umbrella module. A red check means a public statement changed.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib MathEconLib.FairDivision MathEconLib.GameTheory MathEconLib.Welfare
open MathEconLib.Preferences

namespace FairDivisionBivaluedCompatibility

variable {I Good : Type*} [DecidableEq I] [DecidableEq Good] {G : Finset Good}

/-- Bundle-value preferences use the library's preference type. -/
example (w : I → Good → ℝ) (i : I) :
    (valuePreference w i : Preference (Alloc G I)) =
      .ofUtility fun A ↦ bundleValue w i (bundle A i) := rfl

example (q p : ℝ) (H : I → Finset Good) (i : I) (g : Good) :
    bivaluedWeight q p H i g = if g ∈ H i then p else q := rfl

/-- Truthfulness is dominance in the library's outcome game. -/
example (q p : ℝ) (M : (I → Finset Good) → Alloc G I) :
    IsTruthfulRule q p M ↔
      (OutcomeGame.mk M : OutcomeGame I (fun _ ↦ Finset Good) (Alloc G I)).IsDominantStrategyWith
        (fun i H ↦ (valuePreference (bivaluedWeight q p H) i).le) fun _ report ↦ report :=
  Iff.rfl

example (q p : ℝ) (M : (I → Finset Good) → Alloc G I) :
    IsTruthfulRule q p M ↔ ∀ H i report,
      bundleValue (bivaluedWeight q p H) i (bundle (M (Function.update H i report)) i) ≤
        bundleValue (bivaluedWeight q p H) i (bundle (M H) i) :=
  isTruthfulRule_iff q p M

example [Fintype I] {q p : ℝ} (hq : 0 < q) (hqp : q < p) (H : I → Finset Good)
    (A : Alloc G I) :
    IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ A ↔
      ∀ B : Alloc G I, (∀ i, (bundle B i).card = (bundle A i).card) →
        ∑ i, (bundle B i ∩ H i).card ≤ ∑ i, (bundle A i ∩ H i).card :=
  isParetoEfficient_valuePreference_bivaluedWeight_iff hq hqp H A

example [Fintype I] (hI : Fintype.card I = 2) {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    {M : (I → Finset Good) → Alloc G I} (hIC : IsTruthfulRule q p M)
    (hPO : ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H))
    (H H' : I → Finset Good) (i : I) : (bundle (M H) i).card = (bundle (M H') i).card :=
  card_bundle_eq_of_isTruthfulRule hI hq hqp hIC hPO H H' i

example [Fintype I] (hI : Fintype.card I = 2) {q p q' p' : ℝ} (hq : 0 < q) (hqp : q < p)
    (hq' : 0 < q') (hqp' : q' < p') {M : (I → Finset Good) → Alloc G I}
    (hPO : ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) :
    IsTruthfulRule q p M ↔ IsTruthfulRule q' p' M :=
  isTruthfulRule_congr_of_isParetoEfficient hI hq hqp hq' hqp' hPO

example [Fintype I] (hI : Fintype.card I = 2) (hG : G.card = 4) :
    ∃ M : (I → Finset Good) → Alloc G I, ∀ q p : ℝ, 0 < q → q < p →
      IsTruthfulRule q p M ∧ (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
        ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H) :=
  exists_universal_rule_two_four hI hG

example [Fintype I] (hI : Fintype.card I = 2) {k : ℕ} (hG : G.card = 2 * k) {q p : ℝ}
    (hq : 0 < q) (hqp : q < p) (hk : (k : ℝ) * q < ((k : ℝ) - 1) * p)
    {M : (I → Finset Good) → Alloc G I} (hIC : IsTruthfulRule q p M)
    (hEF1 : ∀ H, IsEF1 G (bivaluedWeight q p H) (M H))
    (hPO : ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) :
    ¬ IsUtilityNeutral q p M :=
  not_isUtilityNeutral_of_isTruthfulRule hI hG hq hqp hk hIC hEF1 hPO

example [Fintype I] (hI : Fintype.card I = 2) {k : ℕ} (hG : G.card = 2 * k) {q p : ℝ}
    (hq : 0 < q) (hqp : q < p) :
    (∃ M : (I → Finset Good) → Alloc G I, IsTruthfulRule q p M ∧
      (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) ∧
      IsUtilityNeutral q p M) ↔ ((k : ℝ) - 1) * p ≤ k * q :=
  exists_neutral_rule_iff hI hG hq hqp

example [Fintype I] (hI : Fintype.card I = 2) (hG : G.card = 4) {q p : ℝ} (hq : 0 < q)
    (hqp : q < p) :
    (∃ M : (I → Finset Good) → Alloc G I, IsTruthfulRule q p M ∧
      (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) ∧
      IsUtilityNeutral q p M) ↔ p ≤ 2 * q :=
  exists_neutral_rule_iff_two_four hI hG hq hqp

example (q p : ℝ) (M : (I → Finset Good) → Alloc G I) :
    IsUtilityNeutral q p M ↔ ∀ (H H' : I → Finset Good) (π : Equiv.Perm ↥G),
      (∀ i, H i ⊆ G) → (∀ i, H' i ⊆ G) → (∀ i (g : ↥G), (π g : Good) ∈ H' i ↔ (g : Good) ∈ H i) →
        ∀ i, bundleValue (bivaluedWeight q p H') i (bundle (M H') i) =
          bundleValue (bivaluedWeight q p H) i (bundle (M H) i) :=
  Iff.rfl

end FairDivisionBivaluedCompatibility
