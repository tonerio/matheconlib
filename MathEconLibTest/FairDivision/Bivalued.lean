/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

import MathEconLib.FairDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Bi-valued allocation: boundaries and applications

* Both price inequalities are needed for the price-free characterization of efficiency.
* Two-agent quota rigidity needs two agents, truthfulness for both of them and efficiency; each
  hypothesis has a counterexample without it.
* The universal rule for two agents and four goods is applied on concrete goods, and the
  neutrality impossibility shows that this rule is not utility neutral above the threshold.
* Serial choice of a favourite pair is not EF1, and agents cannot be treated symmetrically.
-/

-- This module only contains checks, which are never public.
set_option linter.privateModule false

open MathEconLib.FairDivision MathEconLib.Welfare

namespace FairDivisionBivalued

/-- An allocation in which one agent holds as many goods as there are gives it everything. -/
theorem eq_const_of_card_eq {I Good : Type*} [DecidableEq I] {G : Finset Good} {A : Alloc G I}
    {c : I} (h : (bundle A c).card = G.card) : A = fun _ ↦ c := by
  funext g
  have := Finset.eq_of_subset_of_card_le (bundle_subset A c) h.ge
  exact coe_mem_bundle.1 (this.symm ▸ g.2)

/-- Giving every good to one agent is efficient at every profile. -/
theorem isParetoEfficient_const {I Good : Type*} [DecidableEq I] [DecidableEq Good] [Finite I]
    {G : Finset Good} (c : I) (H : I → Finset Good) {q p : ℝ} (hq : 0 < q) (hqp : q < p) :
    IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ
      (fun _ : ↥G ↦ c) := by
  have := Fintype.ofFinite I
  rw [isParetoEfficient_valuePreference_bivaluedWeight_iff hq hqp]
  intro B hB
  have hall : (bundle B c).card = G.card := by
    rw [hB, bundle, Finset.filter_true_of_mem (fun _ _ ↦ rfl), Finset.card_map,
      Finset.card_univ, Fintype.card_coe]
  rw [eq_const_of_card_eq hall]

/-! ## The price inequalities -/

section Prices

abbrev two : Finset (Fin 2) := Finset.univ

abbrev high : Fin 2 → Finset (Fin 2) := ![{0}, {1}]

/-- At `q = p` even the allocation that gives each agent the other's good is efficient, although
it does not maximize highly valued assignments. -/
theorem equal_prices :
    IsParetoEfficient (valuePreference (bivaluedWeight 1 1 high)) Set.univ
        (fun g : ↥two ↦ if (g : Fin 2) = 0 then (1 : Fin 2) else 0) ∧
      ¬ IsHighMaximal high (fun g : ↥two ↦ if (g : Fin 2) = 0 then (1 : Fin 2) else 0) := by
  set A : Alloc two (Fin 2) := fun g ↦ if (g : Fin 2) = 0 then 1 else 0 with hA
  have value : ∀ (i : Fin 2) (B : Finset (Fin 2)),
      bundleValue (bivaluedWeight 1 1 high) i B = B.card := fun i B ↦ by
    rw [bundleValue_bivaluedWeight]
    ring
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [isParetoEfficient_valuePreference_iff]
    intro B hB i
    simp only [value, Nat.cast_le] at hB ⊢
    have h0 := hB 0
    have h1 := hB 1
    have sA := sum_card_bundle A
    have sB := sum_card_bundle B
    rw [Fin.sum_univ_two] at sA sB
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  · have := h (fun g ↦ (g : Fin 2)) (by rw [hA]; decide)
    revert this
    rw [hA]
    decide

/-- At `q = 0` an allocation can maximize highly valued assignments for its bundle sizes and still
be inefficient. -/
theorem zero_low_price :
    IsHighMaximal high (fun _ : ↥two ↦ (0 : Fin 2)) ∧
      ¬ IsParetoEfficient (valuePreference (bivaluedWeight 0 1 high)) Set.univ
        (fun _ : ↥two ↦ (0 : Fin 2)) := by
  refine ⟨fun B hB ↦ ?_, fun h ↦ ?_⟩
  · have : (bundle B 0).card = two.card := by
      rw [hB]
      decide
    rw [eq_const_of_card_eq this]
  · rw [isParetoEfficient_valuePreference_iff] at h
    have value : ∀ (i : Fin 2) (B : Finset (Fin 2)),
        bundleValue (bivaluedWeight 0 1 high) i B = (B ∩ high i).card := fun i B ↦ by
      rw [bundleValue_bivaluedWeight]
      ring
    have := h (fun g ↦ (g : Fin 2)) (fun i ↦ by
      rw [value, value, Nat.cast_le]
      fin_cases i <;> decide) 1
    rw [value, value, Nat.cast_le] at this
    revert this
    decide

end Prices

/-! ## Quota rigidity needs two agents -/

section ThreeAgents

/-- The third agent's report decides which of the first two agents receives everything. -/
def bossy (H : Fin 3 → Finset (Fin 2)) : Alloc two (Fin 3) :=
  fun _ ↦ if H 2 = ∅ then 0 else 1

theorem bossy_truthful {q p : ℝ} : IsTruthfulRule q p bossy := by
  rw [isTruthfulRule_iff]
  intro H i report
  obtain rfl | hi := eq_or_ne i 2
  · have : ∀ H' : Fin 3 → Finset (Fin 2), bundle (bossy H') 2 = ∅ := fun H' ↦ by
      refine Finset.eq_empty_of_forall_notMem fun g hg ↦ ?_
      obtain ⟨_, h⟩ := mem_bundle.1 hg
      simp only [bossy] at h
      split at h <;> exact absurd h (by decide)
    rw [this, this]
  · have : bossy (Function.update H i report) = bossy H := by
      funext g
      simp only [bossy, Function.update_of_ne hi.symm]
    rw [this]

/-- Truthfulness and efficiency at every profile do not fix quotas with three agents. -/
theorem three_agents_quota_varies :
    IsTruthfulRule 1 2 bossy ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight 1 2 H)) Set.univ (bossy H)) ∧
      (bundle (bossy fun _ ↦ ∅) 0).card ≠ (bundle (bossy fun _ ↦ {0}) 0).card :=
  ⟨bossy_truthful,
    fun H ↦ isParetoEfficient_const (if H 2 = ∅ then 0 else 1) H one_pos one_lt_two,
    by decide⟩

end ThreeAgents

/-! ## Quota rigidity needs truthfulness for both agents -/

section OneSided

/-- The second agent's report decides who receives everything. -/
def allToOne (H : Fin 2 → Finset (Fin 2)) : Alloc two (Fin 2) :=
  fun _ ↦ if H 1 = ∅ then 0 else 1

/-- The first agent cannot gain by misreporting and every outcome is efficient, but the second
agent can gain, and quotas vary. -/
theorem one_sided :
    (∀ (H : Fin 2 → Finset (Fin 2)) report,
      bundleValue (bivaluedWeight 1 2 H) 0 (bundle (allToOne (Function.update H 0 report)) 0) ≤
        bundleValue (bivaluedWeight 1 2 H) 0 (bundle (allToOne H) 0)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight 1 2 H)) Set.univ (allToOne H)) ∧
      (bundle (allToOne fun _ ↦ ∅) 0).card ≠ (bundle (allToOne fun _ ↦ {0}) 0).card ∧
      ¬ IsTruthfulRule 1 2 allToOne := by
  refine ⟨fun H report ↦ ?_,
    fun H ↦ isParetoEfficient_const (if H 1 = ∅ then 0 else 1) H one_pos one_lt_two,
    by decide, fun h ↦ ?_⟩
  · have : allToOne (Function.update H 0 report) = allToOne H := by
      funext g
      simp only [allToOne, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    rw [this]
  · rw [isTruthfulRule_iff] at h
    have h' := h (fun _ ↦ ∅) 1 {0}
    have h0 : bundle (allToOne fun _ ↦ ∅) 1 = ∅ := by decide
    have h1 : bundle (allToOne (Function.update (fun _ ↦ ∅) 1 {0})) 1 = two := by decide
    rw [h0, h1, bundleValue_bivaluedWeight, bundleValue_empty] at h'
    norm_num at h'

end OneSided

/-! ## Quota rigidity needs efficiency -/

section Inefficient

abbrev three : Finset (Fin 3) := Finset.univ

/-- The second agent takes good `0` alone, or the other two goods. -/
def single : Alloc three (Fin 2) := fun g ↦ if (g : Fin 3) = 0 then 1 else 0

/-- The complementary option. -/
def pair : Alloc three (Fin 2) := fun g ↦ if (g : Fin 3) = 0 then 0 else 1

/-- The second agent picks its favourite of the two options at `q = 1` and `p = 3`. -/
def menu (H : Fin 2 → Finset (Fin 3)) : Alloc three (Fin 2) :=
  if 0 ∈ H 1 ∧ 1 ∉ H 1 ∧ 2 ∉ H 1 then single else pair

private theorem value_one (H : Fin 2 → Finset (Fin 3)) (A : Alloc three (Fin 2))
    (i : Fin 2) : bundleValue (bivaluedWeight 1 3 H) i (bundle A i) =
      (bundle A i).card + 2 * (bundle A i ∩ H i).card := by
  rw [bundleValue_bivaluedWeight]
  ring

private theorem menu_optimal (H : Fin 2 → Finset (Fin 3)) (A : Alloc three (Fin 2))
    (hA : A = single ∨ A = pair) :
    bundleValue (bivaluedWeight 1 3 H) 1 (bundle A 1) ≤
      bundleValue (bivaluedWeight 1 3 H) 1 (bundle (menu H) 1) := by
  have hs : bundle single 1 = {0} := by decide
  have hp : bundle pair 1 = {1, 2} := by decide
  have count : ∀ s : Finset (Fin 3), (({0} : Finset (Fin 3)) ∩ s).card =
      (if (0 : Fin 3) ∈ s then 1 else 0) ∧ (({1, 2} : Finset (Fin 3)) ∩ s).card =
      (if (1 : Fin 3) ∈ s then 1 else 0) + if (2 : Fin 3) ∈ s then 1 else 0 := by
    decide
  rw [value_one, value_one]
  unfold menu
  by_cases h0 : (0 : Fin 3) ∈ H 1 <;> by_cases h1 : (1 : Fin 3) ∈ H 1 <;>
    by_cases h2 : (2 : Fin 3) ∈ H 1 <;> obtain rfl | rfl := hA <;>
    simp only [h0, h1, h2, hs, hp, (count (H 1)).1, (count (H 1)).2, not_true_eq_false,
      not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false] <;>
    norm_num [show ({1, 2} : Finset (Fin 3)).card = 2 from rfl]

theorem menu_truthful : IsTruthfulRule 1 3 menu := by
  rw [isTruthfulRule_iff]
  intro H i report
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have : menu (Function.update H 0 report) = menu H := by
      simp only [menu, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    rw [this]
  · refine menu_optimal H _ ?_
    unfold menu
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A truthful rule with varying quotas; it is not efficient at every profile. -/
theorem menu_quota_varies :
    IsTruthfulRule 1 3 menu ∧
      (bundle (menu fun _ ↦ ∅) 1).card ≠ (bundle (menu fun _ ↦ {0}) 1).card ∧
      ¬ ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight 1 3 H)) Set.univ (menu H) := by
  refine ⟨menu_truthful, by decide, fun h ↦ ?_⟩
  have h' := (isParetoEfficient_valuePreference_bivaluedWeight_iff one_pos (by norm_num) _ _).1
    (h ![{1}, ∅]) (fun g ↦ if (g : Fin 3) = 1 then 0 else 1) (by decide)
  revert h'
  decide

end Inefficient

/-! ## Two agents and four goods -/

section FourGoods

abbrev four : Finset (Fin 4) := Finset.univ

/-- The labels of the four goods. -/
def labels : ↥four ≃ Fin 4 := Equiv.subtypeUnivEquiv Finset.mem_univ

/-- The universal rule for the labelled goods. -/
def rule : (Fin 2 → Finset (Fin 4)) → Alloc four (Fin 2) :=
  priorityRule 0 1 (mirroredRank labels) 2

theorem cover : ∀ i : Fin 2, i = 0 ∨ i = 1 := by omega

/-- The rule is truthful, EF1 and efficient at every price pair with `0 < q < p`. -/
theorem rule_spec {q p : ℝ} (hq : 0 < q) (hqp : q < p) :
    IsTruthfulRule q p rule ∧ (∀ H, IsEF1 four (bivaluedWeight q p H) (rule H)) ∧
      ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (rule H) :=
  ⟨isTruthfulRule_priorityRule (by decide) _ _ cover hqp.le,
    fun H ↦ isEF1_priorityRule_mirroredRank (by decide) cover rfl labels H hq.le hqp.le,
    fun H ↦ isParetoEfficient_priorityRule (by decide) _ _ H cover hq hqp⟩

/-- Truthfulness of the concrete rule transfers from one price pair to another. -/
example : IsTruthfulRule 1 3 rule ↔ IsTruthfulRule 9 10 rule :=
  isTruthfulRule_congr_of_isParetoEfficient rfl one_pos (by norm_num) (by norm_num) (by norm_num)
    (rule_spec (q := 1) (p := 3) one_pos (by norm_num)).2.2

/-- Quota rigidity applied to the concrete rule. -/
example (H H' : Fin 2 → Finset (Fin 4)) (i : Fin 2) :
    (bundle (rule H) i).card = (bundle (rule H') i).card := by
  obtain ⟨hIC, -, hPO⟩ := rule_spec (q := 1) (p := 3) one_pos (by norm_num)
  exact card_bundle_eq_of_isTruthfulRule rfl one_pos (by norm_num) hIC hPO H H' i

/-- Above the threshold the universal rule cannot be utility neutral. -/
theorem rule_not_neutral : ¬ IsUtilityNeutral 1 3 rule := by
  obtain ⟨hIC, hEF1, hPO⟩ := rule_spec (q := 1) (p := 3) one_pos (by norm_num)
  exact not_isUtilityNeutral_of_isTruthfulRule (k := 2) rfl rfl one_pos (by norm_num)
    (by norm_num) hIC hEF1 hPO

/-- Letting the first agent choose its favourite pair and giving the rest to the second agent is
not EF1 above the threshold, whatever the tie-breaking, so the universal rule is not of this
kind. -/
theorem serial_choice_not_isEF1 (M : (Fin 2 → Finset (Fin 4)) → Alloc four (Fin 2))
    (hsize : ∀ H, (bundle (M H) 0).card = 2)
    (hbest : ∀ (H) (A : Alloc four (Fin 2)), (bundle A 0).card = 2 →
      bundleValue (bivaluedWeight 1 3 H) 0 (bundle A 0) ≤
        bundleValue (bivaluedWeight 1 3 H) 0 (bundle (M H) 0)) :
    ¬ IsEF1 four (bivaluedWeight 1 3 fun _ ↦ {0, 1}) (M fun _ ↦ {0, 1}) := by
  intro hEF1
  set H : Fin 2 → Finset (Fin 4) := fun _ ↦ {0, 1} with hH
  have value : ∀ (i : Fin 2) (B : Finset (Fin 4)),
      bundleValue (bivaluedWeight 1 3 H) i B = B.card + 2 * (B ∩ {0, 1}).card := fun i B ↦ by
    rw [bundleValue_bivaluedWeight]
    ring
  have own : bundle (M H) 0 = {0, 1} := by
    set A : Alloc four (Fin 2) := fun g ↦ if (g : Fin 4) = 0 ∨ (g : Fin 4) = 1 then 0 else 1
      with hA
    have hb : bundle A 0 = {0, 1} := by rw [hA]; decide
    have h := hbest H A (by rw [hb]; decide)
    rw [value, value, hb, hsize] at h
    have h2 : 2 ≤ (bundle (M H) 0 ∩ {0, 1}).card := by
      have : (({0, 1} : Finset (Fin 4)) ∩ {0, 1}).card = 2 := by decide
      rw [this, show ({0, 1} : Finset (Fin 4)).card = 2 from rfl] at h
      have h' : (2 : ℝ) + 2 * 2 ≤ 2 + 2 * (bundle (M H) 0 ∩ {0, 1}).card := by exact_mod_cast h
      have : (2 : ℝ) ≤ (bundle (M H) 0 ∩ {0, 1}).card := by linarith
      exact_mod_cast this
    have hsub : bundle (M H) 0 ∩ {0, 1} = bundle (M H) 0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hsize]; exact h2)
    exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 hsub)
      (by rw [hsize]; decide)
  have other : bundle (M H) 1 = {2, 3} := by
    have hcompl : bundle (M H) 1 = four \ bundle (M H) 0 := by
      ext g
      have hg : g ∈ four := Finset.mem_univ g
      rw [Finset.mem_sdiff, mem_bundle, mem_bundle]
      constructor
      · rintro ⟨h, h1⟩
        exact ⟨hg, fun ⟨_, h0⟩ ↦ absurd (h1.symm.trans h0) (by decide)⟩
      · rintro ⟨_, h0⟩
        refine ⟨hg, ?_⟩
        obtain h | h := cover (M H ⟨g, hg⟩)
        · exact absurd ⟨hg, h⟩ h0
        · exact h
    rw [hcompl, own]
    decide
  obtain ⟨g, hg, hle⟩ := isEF1_iff.1 hEF1 1 0 (by rw [own]; decide)
  rw [own] at hg hle
  rw [value, value, other] at hle
  have : ∀ x ∈ ({0, 1} : Finset (Fin 4)), ((({0, 1} : Finset (Fin 4)).erase x).card = 1 ∧
      ((({0, 1} : Finset (Fin 4)).erase x) ∩ {0, 1}).card = 1) := by decide
  rw [(this g hg).1, (this g hg).2,
    show (({2, 3} : Finset (Fin 4)) ∩ {0, 1}).card = 0 from by decide,
    show ({2, 3} : Finset (Fin 4)).card = 2 from rfl] at hle
  norm_num at hle

/-- No complete rule can also treat the two agents symmetrically at `p = 2 * q`: when both report
the same single good, equal values would need an odd split of four goods. -/
theorem no_symmetric_values (A : Alloc four (Fin 2)) :
    bundleValue (bivaluedWeight 1 2 fun _ : Fin 2 ↦ {0}) 0 (bundle A 0) ≠
      bundleValue (bivaluedWeight 1 2 fun _ : Fin 2 ↦ {0}) 1 (bundle A 1) := by
  intro h
  rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight] at h
  have hsize : (bundle A 0).card + (bundle A 1).card = 4 := by
    simpa [Fin.sum_univ_two] using sum_card_bundle A
  have hgood : ∀ i, (bundle A i ∩ {0}).card =
      if A ⟨0, Finset.mem_univ _⟩ = i then 1 else 0 := by
    intro i
    split
    · rename_i hi
      rw [Finset.inter_singleton_of_mem (mem_bundle.2 ⟨_, hi⟩), Finset.card_singleton]
    · rename_i hi
      rw [Finset.inter_singleton_of_notMem fun hm ↦ ?_, Finset.card_empty]
      obtain ⟨_, hm⟩ := mem_bundle.1 hm
      exact hi hm
  have hhigh : (bundle A 0 ∩ {0}).card + (bundle A 1 ∩ {0}).card = 1 := by
    rw [hgood, hgood]
    obtain h0 | h1 := cover (A ⟨0, Finset.mem_univ _⟩)
    · simp [h0]
    · simp [h1]
  have h' : ((bundle A 0).card : ℝ) + (bundle A 0 ∩ {0}).card =
      (bundle A 1).card + (bundle A 1 ∩ {0}).card := by
    linear_combination h
  have h'' : (bundle A 0).card + (bundle A 0 ∩ {0}).card =
      (bundle A 1).card + (bundle A 1 ∩ {0}).card := by exact_mod_cast h'
  omega

/-- Both agents report goods `0` and `1`: each receives one of them. -/
example : bundle (rule fun _ ↦ {0, 1}) 0 = {0, 3} ∧ bundle (rule fun _ ↦ {0, 1}) 1 = {1, 2} := by
  decide

/-- At the threshold `p = 2 * q` a neutral rule exists. -/
example : ∃ M : (Fin 2 → Finset (Fin 4)) → Alloc four (Fin 2), IsTruthfulRule 1 2 M ∧
    (∀ H, IsEF1 four (bivaluedWeight 1 2 H) (M H)) ∧
    (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight 1 2 H)) Set.univ (M H)) ∧
    IsUtilityNeutral 1 2 M :=
  (exists_neutral_rule_iff_two_four rfl rfl one_pos one_lt_two).2 (by norm_num)

/-- For six goods the threshold is `q / p = 2 / 3`: a neutral rule exists at prices `2, 3` and
not at prices `3, 5`. -/
example :
    (∃ M : (Fin 2 → Finset (Fin 6)) → Alloc Finset.univ (Fin 2), IsTruthfulRule 2 3 M ∧
      (∀ H, IsEF1 Finset.univ (bivaluedWeight 2 3 H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight 2 3 H)) Set.univ (M H)) ∧
      IsUtilityNeutral 2 3 M) ∧
    ¬ ∃ M : (Fin 2 → Finset (Fin 6)) → Alloc Finset.univ (Fin 2), IsTruthfulRule 3 5 M ∧
      (∀ H, IsEF1 Finset.univ (bivaluedWeight 3 5 H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight 3 5 H)) Set.univ (M H)) ∧
      IsUtilityNeutral 3 5 M := by
  refine ⟨(exists_neutral_rule_iff (k := 3) rfl rfl two_pos (by norm_num)).2 (by norm_num),
    fun h ↦ ?_⟩
  have := (exists_neutral_rule_iff (k := 3) rfl rfl (by norm_num) (by norm_num)).1 h
  norm_num at this

/-- Efficiency of an allocation does not depend on the prices. -/
example (H : Fin 2 → Finset (Fin 4)) (A : Alloc four (Fin 2)) :
    IsParetoEfficient (valuePreference (bivaluedWeight 1 2 H)) Set.univ A ↔
      IsParetoEfficient (valuePreference (bivaluedWeight 9 10 H)) Set.univ A :=
  isParetoEfficient_bivaluedWeight_congr one_pos one_lt_two (by norm_num) (by norm_num) H A

end FourGoods

end FairDivisionBivalued
