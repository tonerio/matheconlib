/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.Fairness
public import MathEconLib.Welfare.Pareto
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bi-valued goods and Pareto efficiency

Under bi-valued additive valuations each agent `i` has a set `H i` of highly valued goods, values
each of them at `p` and every other good at `q`, where `0 < q < p`. An agent's value of a bundle
then depends only on the bundle's size and on the number of highly valued goods in it.

`isParetoEfficient_valuePreference_bivaluedWeight_iff` characterizes Pareto efficiency among all
allocations: an allocation is efficient exactly when no allocation with the same bundle sizes
gives more goods to agents who value them highly. The right-hand side does not mention `q` or
`p`, so the set of efficient allocations is the same for all such prices. Both inequalities are
needed: at `q = p` every allocation is efficient, and at `q = 0` bundle sizes no longer matter.

The proof follows the agents reachable from a good held by an agent who does not value it highly,
passing through goods that their owners and the next agent both value highly. If a reachable
agent holds a good it does not value highly, a sequence of exchanges of two goods keeps every
bundle size and yields a Pareto improvement. Otherwise a counting bound rules out improvements.

## Main definitions

* `valuePreference w i`: agent `i`'s preference over allocations induced by its bundle value.
* `bivaluedWeight q p H`: weight `p` on the goods of `H i` and `q` on the other goods.
* `highCount H A i`: the number of goods in `i`'s bundle that `i` values highly.
* `IsHighMaximal H A`: no allocation with the same bundle sizes has a larger total `highCount`.

## Main statements

* `bundleValue_bivaluedWeight`: bundle values in terms of size and number of highly valued goods.
* `isParetoEfficient_valuePreference_iff`: efficiency in terms of bundle values.
* `isParetoEfficient_valuePreference_bivaluedWeight_iff`: the price-free characterization.
* `isParetoEfficient_bivaluedWeight_congr`: invariance of efficiency to the two prices.
* `isEF1_bivaluedWeight_of_card_le`, `isEF1_bivaluedWeight_of_card_eq`: criteria for EF1 in terms
  of bundle sizes and highly valued goods.

## Tags

bi-valued valuations, Pareto efficiency, indivisible goods
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Preferences Welfare

variable {I Good : Type*} [DecidableEq I] {G : Finset Good}

/-- Agent `i` compares allocations by the additive value of its own bundle. -/
def valuePreference (w : I → Good → ℝ) (i : I) : Preference (Alloc G I) :=
  .ofUtility fun A ↦ bundleValue w i (bundle A i)

/-- Comparing allocations compares the agent's bundles under `additivePreference`. -/
theorem valuePreference_eq_comap (w : I → Good → ℝ) (i : I) :
    (valuePreference w i : Preference (Alloc G I)) =
      (additivePreference w i).comap fun A ↦ bundle A i :=
  rfl

@[simp]
theorem valuePreference_le_iff (w : I → Good → ℝ) (i : I) (A B : Alloc G I) :
    (valuePreference w i).le A B ↔
      bundleValue w i (bundle A i) ≤ bundleValue w i (bundle B i) :=
  Iff.rfl

/-- Efficiency among all allocations: an allocation that makes nobody worse off makes nobody
better off. -/
theorem isParetoEfficient_valuePreference_iff (w : I → Good → ℝ) (A : Alloc G I) :
    IsParetoEfficient (valuePreference w) Set.univ A ↔
      ∀ B : Alloc G I, (∀ i, bundleValue w i (bundle A i) ≤ bundleValue w i (bundle B i)) →
        ∀ i, bundleValue w i (bundle B i) ≤ bundleValue w i (bundle A i) := by
  rw [isParetoEfficient_iff]
  simp only [Set.mem_univ, true_and, true_implies, ParetoImprovement,
    unanimousPreference_le_iff, not_and, not_exists]
  refine forall_congr' fun B ↦ ?_
  simp only [valuePreference, Preference.ofUtility_le_iff, Preference.ofUtility_lt_iff, not_lt]

variable [DecidableEq Good]

/-- Bi-valued weights: `p` on the goods an agent values highly and `q` on all other goods. -/
def bivaluedWeight (q p : ℝ) (H : I → Finset Good) : I → Good → ℝ :=
  fun i g ↦ if g ∈ H i then p else q

/-- The number of goods that agent `i` receives and values highly. -/
def highCount (H : I → Finset Good) (A : Alloc G I) (i : I) : ℕ :=
  (bundle A i ∩ H i).card

omit [DecidableEq I] in
theorem nonnegOn_bivaluedWeight {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (H : I → Finset Good) :
    NonnegOn G (bivaluedWeight q p H) := fun i g _ ↦ by
  unfold bivaluedWeight
  split <;> assumption

omit [DecidableEq I] in
theorem bundleValue_bivaluedWeight (q p : ℝ) (H : I → Finset Good) (i : I) (B : Finset Good) :
    bundleValue (bivaluedWeight q p H) i B = q * B.card + (p - q) * (B ∩ H i).card := by
  have h : ((B \ H i).card : ℝ) + (B ∩ H i).card = B.card := mod_cast
    Finset.card_sdiff_add_card_inter B (H i)
  simp only [bundleValue, bivaluedWeight, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
  linear_combination q * h

theorem highCount_le_card (H : I → Finset Good) (A : Alloc G I) (i : I) :
    highCount H A i ≤ (bundle A i).card :=
  Finset.card_le_card Finset.inter_subset_left

theorem highCount_eq_card_filter (H : I → Finset Good) (A : Alloc G I) (i : I) :
    highCount H A i = (Finset.univ.filter fun g : ↥G ↦ A g = i ∧ (g : Good) ∈ H i).card := by
  rw [highCount, bundle, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map,
    Finset.filter_filter]
  rfl

omit [DecidableEq Good] in
/-- Permuting the goods among their owners preserves every bundle size. -/
theorem card_bundle_comp_perm (A : Alloc G I) (σ : Equiv.Perm ↥G) (i : I) :
    (bundle (A ∘ σ : Alloc G I) i).card = (bundle A i).card := by
  simp only [bundle, Finset.card_map]
  exact Finset.card_equiv σ (by simp)

/-- No allocation with the same bundle sizes gives more goods to agents who value them highly. -/
def IsHighMaximal [Fintype I] (H : I → Finset Good) (A : Alloc G I) : Prop :=
  ∀ B : Alloc G I, (∀ i, (bundle B i).card = (bundle A i).card) →
    ∑ i, highCount H B i ≤ ∑ i, highCount H A i

/-! ### Criteria for EF1 -/

/-- A criterion for EF1 under bi-valued weights: nobody has fewer goods than another agent, and
nobody sees more than one extra highly valued good in another bundle. -/
theorem isEF1_bivaluedWeight_of_card_le {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    {H : I → Finset Good} {A : Alloc G I}
    (h : ∀ i j, i ≠ j → (bundle A j).card ≤ (bundle A i).card ∧
      (bundle A j ∩ H i).card ≤ highCount H A i + 1) :
    IsEF1 G (bivaluedWeight q p H) A := by
  rw [isEF1_iff_forall_ne (nonnegOn_bivaluedWeight hq (hq.trans hqp) H)]
  intro i j hij hne
  obtain ⟨hcard, hhigh⟩ := h i j hij
  have key : ∀ g ∈ bundle A j,
      (((bundle A j).erase g ∩ H i).card : ℝ) ≤ highCount H A i →
      bundleValue (bivaluedWeight q p H) i ((bundle A j).erase g) ≤
        bundleValue (bivaluedWeight q p H) i (bundle A i) := by
    intro g hg hle
    have hsize : (((bundle A j).erase g).card : ℝ) ≤ (bundle A i).card :=
      mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans hcard
    rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight]
    simp only [highCount] at hle
    exact add_le_add (mul_le_mul_of_nonneg_left hsize hq)
      (mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hqp))
  obtain hempty | ⟨g, hg⟩ := (bundle A j ∩ H i).eq_empty_or_nonempty
  · obtain ⟨g, hg⟩ := hne
    refine ⟨g, hg, key g hg ?_⟩
    rw [Finset.erase_inter, hempty, Finset.erase_empty, Finset.card_empty, Nat.cast_zero]
    exact Nat.cast_nonneg _
  · obtain ⟨hgj, -⟩ := Finset.mem_inter.1 hg
    refine ⟨g, hgj, key g hgj ?_⟩
    rw [Finset.erase_inter, Finset.card_erase_of_mem hg]
    exact_mod_cast Nat.sub_le_of_le_add hhigh

/-- With `k` goods for everyone and `(k - 1) * p ≤ k * q`, any allocation is EF1. -/
theorem isEF1_bivaluedWeight_of_card_eq {q p : ℝ} (hqp : q ≤ p) {k : ℕ}
    (hk : ((k : ℝ) - 1) * p ≤ k * q) (H : I → Finset Good) {A : Alloc G I}
    (hA : ∀ i, (bundle A i).card = k) : IsEF1 G (bivaluedWeight q p H) A := by
  intro i j ⟨g, hg⟩
  refine ⟨g, hg, ?_⟩
  rw [additivePreference_le_iff]
  have hk1 : 1 ≤ k := hA j ▸ Finset.card_pos.2 ⟨g, hg⟩
  have herase : (((bundle A j).erase g).card : ℝ) = k - 1 := by
    rw [Finset.card_erase_of_mem hg, hA, Nat.cast_sub hk1, Nat.cast_one]
  have hhigh : ((((bundle A j).erase g) ∩ H i).card : ℝ) ≤ k - 1 := herase ▸
    mod_cast Finset.card_le_card Finset.inter_subset_left
  rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, herase, hA]
  have hown : (0 : ℝ) ≤ (bundle A i ∩ H i).card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hhigh (sub_nonneg.2 hqp),
    mul_nonneg (sub_nonneg.2 hqp) hown]

/-! ### Reachability and exchanges -/

/-- Agents reachable within `n` exchange steps from a good that its owner does not value highly. -/
private def ReachIn (H : I → Finset Good) (A : Alloc G I) : ℕ → I → Prop
  | 0, i => ∃ g : ↥G, (g : Good) ∉ H (A g) ∧ (g : Good) ∈ H i
  | n + 1, i => ReachIn H A n i ∨
      ∃ g : ↥G, ReachIn H A n (A g) ∧ (g : Good) ∈ H (A g) ∧ (g : Good) ∈ H i

omit [DecidableEq I] [DecidableEq Good] in
private theorem ReachIn.mono {H : I → Finset Good} {A : Alloc G I} {m n : ℕ} {i : I}
    (h : ReachIn H A m i) (hmn : m ≤ n) : ReachIn H A n i := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact Or.inl ih

/-- The effect of exchanging the owners of two goods on one agent's number of highly valued
goods. -/
private theorem highCount_comp_swap (H : I → Finset Good) (A : Alloc G I) {z g : ↥G}
    (hzg : z ≠ g) (k : I) :
    highCount H (A ∘ Equiv.swap z g : Alloc G I) k
        + (if A z = k ∧ (z : Good) ∈ H k then 1 else 0)
        + (if A g = k ∧ (g : Good) ∈ H k then 1 else 0)
      = highCount H A k
        + (if A g = k ∧ (z : Good) ∈ H k then 1 else 0)
        + (if A z = k ∧ (g : Good) ∈ H k then 1 else 0) := by
  simp only [highCount_eq_card_filter, Finset.card_filter]
  have hsub : {z, g} ⊆ (Finset.univ : Finset ↥G) := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub
    (f := fun x : ↥G ↦ if A x = k ∧ (x : Good) ∈ H k then 1 else 0),
    Finset.sum_pair hzg, Finset.sum_pair hzg]
  have hrest : ∀ x ∈ Finset.univ \ {z, g},
      (if (A ∘ Equiv.swap z g) x = k ∧ (x : Good) ∈ H k then 1 else 0)
        = (if A x = k ∧ (x : Good) ∈ H k then 1 else 0 : ℕ) := fun x hx ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hx
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  rw [Finset.sum_congr rfl hrest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  omega

/-- If the owner of a good it does not value highly is reachable, exchanges preserve all bundle
sizes, lose no highly valued good for anyone and gain one for that owner. -/
private theorem exists_improvement (H : I → Finset Good) (n : ℕ) (A : Alloc G I) (z : ↥G)
    (hreach : ReachIn H A n (A z)) (hlow : (z : Good) ∉ H (A z)) :
    ∃ B : Alloc G I, (∀ k, (bundle B k).card = (bundle A k).card) ∧
      (∀ k, highCount H A k ≤ highCount H B k) ∧
      highCount H A (A z) < highCount H B (A z) := by
  induction n generalizing A z with
  | zero =>
    obtain ⟨g, hg, hgz⟩ := hreach
    have hzg : z ≠ g := by rintro rfl; exact hlow hgz
    have hown : A g ≠ A z := fun h ↦ hg (h ▸ hgz)
    refine ⟨A ∘ Equiv.swap z g, card_bundle_comp_perm A _, fun k ↦ ?_, ?_⟩
    · have h := highCount_comp_swap H A hzg k
      have h1 : ¬ (A z = k ∧ (z : Good) ∈ H k) := fun ⟨e, m⟩ ↦ hlow (e ▸ m)
      have h2 : ¬ (A g = k ∧ (g : Good) ∈ H k) := fun ⟨e, m⟩ ↦ hg (e ▸ m)
      simp only [ite_eq_right h1, ite_eq_right h2, add_zero] at h
      omega
    · have h := highCount_comp_swap H A hzg (A z)
      simp only [hlow, hown, hgz, and_true, and_false, ite_true, ite_false, add_zero] at h
      omega
  | succ n ih =>
    by_cases hz : ReachIn H A n (A z)
    · exact ih A z hz hlow
    obtain h | ⟨g, hg, hgg, hgz⟩ := hreach
    · exact ih A z h hlow
    have hzg : z ≠ g := by rintro rfl; exact hlow hgz
    have hown : A g ≠ A z := fun h ↦ hz (h ▸ hg)
    set B : Alloc G I := A ∘ Equiv.swap z g with hB
    have hBz : B z = A g := by simp [hB]
    have hcount := highCount_comp_swap H A hzg
    have hgain : highCount H B (A z) = highCount H A (A z) + 1 := by
      have h := hcount (A z)
      simp only [hlow, hown, hgz, and_true, and_false, ite_true, ite_false, add_zero] at h
      exact h
    have hother : ∀ k, k ≠ A z → k ≠ A g → highCount H B k = highCount H A k := by
      intro k hkz hkg
      have h := hcount k
      simp only [Ne.symm hkz, Ne.symm hkg, false_and, ite_false, add_zero] at h
      exact h
    have hmid : highCount H B (A g) + 1 =
        highCount H A (A g) + if (z : Good) ∈ H (A g) then 1 else 0 := by
      have h := hcount (A g)
      simp only [hown.symm, hgg, false_and, true_and, ite_false, ite_true, add_zero] at h
      exact h
    by_cases hzj : (z : Good) ∈ H (A g)
    · refine ⟨B, card_bundle_comp_perm A _, fun k ↦ ?_, by omega⟩
      by_cases hkz : k = A z
      · subst hkz; omega
      by_cases hkg : k = A g
      · subst hkg
        simp only [hzj, ite_true] at hmid
        omega
      exact (hother k hkz hkg).ge
    -- The owner of `g` now holds `z`, which it does not value highly, and stays reachable.
    have keep : ∀ m, m ≤ n → ∀ k, ReachIn H A m k → ReachIn H B m k := by
      intro m
      induction m with
      | zero =>
        intro _ k ⟨x, hx, hxk⟩
        by_cases hxz : x = z
        · exact ⟨z, hBz ▸ hzj, hxz ▸ hxk⟩
        have hxg : x ≠ g := fun e ↦ hx (e ▸ hgg)
        have hBx : B x = A x := by simp [hB, Equiv.swap_apply_of_ne_of_ne hxz hxg]
        exact ⟨x, hBx ▸ hx, hxk⟩
      | succ m ihm =>
        intro hm k hk
        obtain hk | ⟨x, hx, hxx, hxk⟩ := hk
        · exact Or.inl (ihm (by omega) k hk)
        have hxz : x ≠ z := fun e ↦ hlow (e ▸ hxx)
        by_cases hxg : x = g
        · subst hxg
          have hnext : ReachIn H A (m + 1) (A z) := Or.inr ⟨x, hx, hxx, hgz⟩
          exact absurd (hnext.mono hm) hz
        have hBx : B x = A x := by simp [hB, Equiv.swap_apply_of_ne_of_ne hxz hxg]
        exact Or.inr ⟨x, hBx ▸ ihm (by omega) _ hx, hBx ▸ hxx, hxk⟩
    obtain ⟨C, hcard, hge, hgt⟩ :=
      ih B z (hBz ▸ keep n le_rfl _ hg) (hBz ▸ hzj)
    rw [hBz] at hgt
    simp only [hzj, ite_false, add_zero] at hmid
    refine ⟨C, fun k ↦ (hcard k).trans (card_bundle_comp_perm A _ k), fun k ↦ ?_, ?_⟩
    · by_cases hkz : k = A z
      · subst hkz
        have := hge (A z)
        omega
      by_cases hkg : k = A g
      · subst hkg
        omega
      exact (hother k hkz hkg).ge.trans (hge k)
    · have := hge (A z)
      omega

/-- Agents reachable after any number of steps. -/
private def Reach (H : I → Finset Good) (A : Alloc G I) (i : I) : Prop :=
  ∃ n, ReachIn H A n i

/-- Agents that are not reachable cannot jointly receive more highly valued goods. -/
private theorem sum_highCount_not_reach_le [Fintype I] (H : I → Finset Good) (A B : Alloc G I)
    [DecidablePred (Reach H A)] :
    ∑ i ∈ Finset.univ.filter (¬ Reach H A ·), highCount H B i ≤
      ∑ i ∈ Finset.univ.filter (¬ Reach H A ·), highCount H A i := by
  set N := Finset.univ.filter (¬ Reach H A ·) with hN
  set T := Finset.univ.filter fun g : ↥G ↦ ¬ Reach H A (A g) ∧ (g : Good) ∈ H (A g) with hT
  have hB : ∀ i ∈ N, highCount H B i ≤ (T.filter fun g ↦ B g = i).card := by
    intro i hi
    rw [highCount_eq_card_filter]
    refine Finset.card_le_card fun g hg ↦ ?_
    simp only [hN, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hg hi ⊢
    obtain ⟨rfl, hgi⟩ := hg
    have hhigh : (g : Good) ∈ H (A g) := by
      by_contra h
      exact hi ⟨0, g, h, hgi⟩
    exact ⟨⟨fun ⟨n, hn⟩ ↦ hi ⟨n + 1, Or.inr ⟨g, hn, hhigh, hgi⟩⟩, hhigh⟩, rfl⟩
  have hA : ∀ i ∈ N, highCount H A i = (T.filter fun g ↦ A g = i).card := by
    intro i hi
    rw [highCount_eq_card_filter]
    congr 1
    ext g
    simp only [hN, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨fun ⟨e, h⟩ ↦ ⟨⟨e ▸ hi, e ▸ h⟩, e⟩, fun ⟨⟨_, h⟩, e⟩ ↦ ⟨e, e ▸ h⟩⟩
  calc ∑ i ∈ N, highCount H B i ≤ ∑ i ∈ N, (T.filter fun g ↦ B g = i).card :=
        Finset.sum_le_sum hB
    _ ≤ T.card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        exact Finset.card_filter_le _ _
    _ = ∑ i ∈ N, (T.filter fun g ↦ A g = i).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem]
        intro g hg
        simp only [hN, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact hg.1
    _ = ∑ i ∈ N, highCount H A i := (Finset.sum_congr rfl hA).symm

/-! ### The characterization -/

/-- **Price-free characterization of Pareto efficiency.** For bi-valued additive valuations with
`0 < q < p`, an allocation is Pareto efficient among all allocations exactly when it maximizes the
total number of goods given to agents who value them highly, among allocations with the same
bundle sizes. -/
theorem isParetoEfficient_valuePreference_bivaluedWeight_iff [Fintype I] {q p : ℝ} (hq : 0 < q)
    (hqp : q < p) (H : I → Finset Good) (A : Alloc G I) :
    IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ A ↔ IsHighMaximal H A := by
  classical
  have hp : 0 < p := hq.trans hqp
  have ha : 0 < p - q := sub_pos.2 hqp
  have value : ∀ (B : Alloc G I) (i : I),
      bundleValue (bivaluedWeight q p H) i (bundle B i) =
        q * (bundle B i).card + (p - q) * highCount H B i :=
    fun B i ↦ bundleValue_bivaluedWeight q p H i _
  -- Exchanges turn a reachable owner of a low good into an improvement with the same sizes.
  have improve : (∃ g : ↥G, Reach H A (A g) ∧ (g : Good) ∉ H (A g)) →
      ∃ C : Alloc G I, (∀ k, (bundle C k).card = (bundle A k).card) ∧
        (∀ k, highCount H A k ≤ highCount H C k) ∧
        ∃ k, highCount H A k < highCount H C k := by
    rintro ⟨g, ⟨n, hn⟩, hg⟩
    obtain ⟨C, hcard, hge, hgt⟩ := exists_improvement H n A g hn hg
    exact ⟨C, hcard, hge, _, hgt⟩
  -- Without such an owner, reachable agents value everything they hold highly.
  have saturated : (¬ ∃ g : ↥G, Reach H A (A g) ∧ (g : Good) ∉ H (A g)) →
      ∀ i, Reach H A i → highCount H A i = (bundle A i).card := by
    intro h i hi
    refine congrArg Finset.card (Finset.inter_eq_left.2 fun g hg ↦ ?_)
    obtain ⟨hgG, rfl⟩ := mem_bundle.1 hg
    by_contra hlow
    exact h ⟨⟨g, hgG⟩, hi, hlow⟩
  rw [isParetoEfficient_valuePreference_iff]
  constructor
  · intro hPO B hB
    by_contra hlt
    have hex : ∃ g : ↥G, Reach H A (A g) ∧ (g : Good) ∉ H (A g) := by
      by_contra h
      refine hlt ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (Reach H A) (highCount H B),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (Reach H A) (highCount H A)]
      refine Nat.add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) (sum_highCount_not_reach_le H A B)
      rw [saturated h i (Finset.mem_filter.1 hi).2, ← hB i]
      exact highCount_le_card H B i
    obtain ⟨C, hcard, hge, k, hk⟩ := improve hex
    have hle : ∀ i, bundleValue (bivaluedWeight q p H) i (bundle A i) ≤
        bundleValue (bivaluedWeight q p H) i (bundle C i) := fun i ↦ by
      rw [value, value, hcard]
      gcongr
      exact hge i
    refine (hPO C hle k).not_gt ?_
    rw [value, value, hcard]
    gcongr
  · intro hmax B hB
    have hsat : ∀ i, Reach H A i → highCount H A i = (bundle A i).card := by
      refine saturated fun hex ↦ ?_
      obtain ⟨C, hcard, hge, k, hk⟩ := improve hex
      exact (hmax C hcard).not_gt
        (Finset.sum_lt_sum (fun i _ ↦ hge i) ⟨k, Finset.mem_univ _, hk⟩)
    set R := Finset.univ.filter (Reach H A) with hR
    set N := Finset.univ.filter (¬ Reach H A ·) with hN
    have valueB : ∀ i, bundleValue (bivaluedWeight q p H) i (bundle B i) ≤
        p * (bundle B i).card := fun i ↦ by
      have h : (highCount H B i : ℝ) ≤ (bundle B i).card := mod_cast highCount_le_card H B i
      rw [value]
      nlinarith
    have valueA : ∀ i ∈ R, bundleValue (bivaluedWeight q p H) i (bundle A i) =
        p * (bundle A i).card := fun i hi ↦ by
      rw [value, hsat i (Finset.mem_filter.1 hi).2]
      ring
    -- Reachable agents need at least as many goods under `B`.
    have hR_le : ∀ i ∈ R, ((bundle A i).card : ℝ) ≤ (bundle B i).card := fun i hi ↦
      le_of_mul_le_mul_left ((valueA i hi).ge.trans ((hB i).trans (valueB i))) hp
    -- So do the other agents, jointly, because they cannot receive more highly valued goods.
    have hNhigh : ∑ i ∈ N, (highCount H B i : ℝ) ≤ ∑ i ∈ N, (highCount H A i : ℝ) := by
      simpa only [Nat.cast_sum] using
        (Nat.cast_le (α := ℝ)).2 (sum_highCount_not_reach_le H A B)
    have hsumN : ∀ C : Alloc G I, ∑ i ∈ N, bundleValue (bivaluedWeight q p H) i (bundle C i) =
        q * ∑ i ∈ N, ((bundle C i).card : ℝ) + (p - q) * ∑ i ∈ N, (highCount H C i : ℝ) := by
      intro C
      simp only [value, Finset.sum_add_distrib, Finset.mul_sum]
    have hNval := Finset.sum_le_sum (s := N) fun i _ ↦ hB i
    rw [hsumN, hsumN] at hNval
    have hN_le : ∑ i ∈ N, ((bundle A i).card : ℝ) ≤ ∑ i ∈ N, ((bundle B i).card : ℝ) :=
      le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left hNhigh ha.le]) hq
    have total : ∀ C : Alloc G I,
        ∑ i ∈ R, ((bundle C i).card : ℝ) + ∑ i ∈ N, ((bundle C i).card : ℝ) = G.card := by
      intro C
      rw [hR, hN, Finset.sum_filter_add_sum_filter_not, ← Nat.cast_sum, sum_card_bundle]
    have hR_sum := Finset.sum_le_sum hR_le
    have hReq : ∀ i ∈ R, ((bundle A i).card : ℝ) = (bundle B i).card :=
      (Finset.sum_eq_sum_iff_of_le hR_le).1 (le_antisymm hR_sum (by
        linarith [total A, total B]))
    have hNeq : ∑ i ∈ N, ((bundle B i).card : ℝ) = ∑ i ∈ N, ((bundle A i).card : ℝ) := by
      linarith [total A, total B, Finset.sum_congr rfl hReq]
    have hNvals : ∀ i ∈ N, bundleValue (bivaluedWeight q p H) i (bundle A i) =
        bundleValue (bivaluedWeight q p H) i (bundle B i) := by
      refine (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hB i).1
        (le_antisymm (Finset.sum_le_sum fun i _ ↦ hB i) ?_)
      rw [hsumN, hsumN, hNeq]
      nlinarith [mul_le_mul_of_nonneg_left hNhigh ha.le]
    intro i
    by_cases hi : Reach H A i
    · have hiR : i ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      rw [valueA i hiR, hReq i hiR]
      exact valueB i
    · exact (hNvals i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).ge

/-- Pareto efficiency of an allocation does not depend on the two prices, as long as
`0 < q < p`. -/
theorem isParetoEfficient_bivaluedWeight_congr [Finite I] {q p q' p' : ℝ} (hq : 0 < q)
    (hqp : q < p) (hq' : 0 < q') (hqp' : q' < p') (H : I → Finset Good) (A : Alloc G I) :
    IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ A ↔
      IsParetoEfficient (valuePreference (bivaluedWeight q' p' H)) Set.univ A := by
  have := Fintype.ofFinite I
  rw [isParetoEfficient_valuePreference_bivaluedWeight_iff hq hqp,
    isParetoEfficient_valuePreference_bivaluedWeight_iff hq' hqp']

end MathEconLib.FairDivision
