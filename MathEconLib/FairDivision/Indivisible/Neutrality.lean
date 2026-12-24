/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.PriorityRule

/-!
# The neutrality threshold for two agents

A rule is neutral in utilities if relabelling the available goods leaves every agent's realized
bundle value unchanged. Only goods are relabelled: a complete deterministic rule cannot also
treat agents symmetrically, for instance when both report the same single good.

For two agents and `2 * k` goods there is a sharp threshold in the price ratio: a truthful, EF1,
Pareto efficient and utility-neutral rule exists exactly when `(k - 1) * p ≤ k * q`, that is,
when `q / p ≥ (k - 1) / k`. For four goods this is `p ≤ 2 * q`.

Above the threshold, quota rigidity and EF1 give `k` goods to each agent at every profile. Let
both agents report the same `k` goods `X`, and let `S` be the first agent's bundle, containing
`r` goods of `X`. EF1 gives `0 < r < k`. Truthfulness forces the first agent to receive `S` when
it reports `S`, and the second agent to receive the complement of `S` when it reports that
complement. By neutrality, the first agent receives exactly what it reports whenever the two
reports are `k`-sets sharing `r` goods, and the second agent does so whenever they share `k - r`
goods. Whichever of `r` and `k - r` is at most `k / 2` then yields a profitable misreport.

At or below the threshold, the priority rule that ranks commonly reported goods before unreported
goods is neutral. The universal rule of `exists_universal_rule_two_four` shows that for four
goods the impossibility disappears without neutrality.

## Main definitions

* `IsUtilityNeutral q p M`: realized values are invariant to relabelling the goods.
* `commonFirstRank e`: the rank of the neutral priority rule.

## Main statements

* `not_isUtilityNeutral_of_isTruthfulRule`: the impossibility above the threshold.
* `exists_neutral_rule_of_le`: neutral rules for `2 * k` goods when `(k - 1) * p ≤ k * q`.
* `exists_neutral_rule_iff`: the sharp threshold for `2 * k` goods.
* `exists_neutral_rule_iff_two_four`: the threshold `p ≤ 2 * q` for four goods.

## References

Xiaolin Bu and Biaoshuai Tao, *Truthful and Almost Envy-Free Mechanism of Allocating Indivisible
Goods: the Power of Randomness*, [arXiv:2407.13634](https://arxiv.org/abs/2407.13634), Section 9.
The paper gives a randomized truthful, EF1 and Pareto optimal mechanism for bi-valued valuations
and conjectures that no deterministic one exists. The results here concern two agents and do not
settle that conjecture.

## Tags

neutrality, strategyproofness, EF1, bi-valued valuations, impossibility
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Welfare

variable {I Good : Type*} [DecidableEq I] [DecidableEq Good] {G : Finset Good}

/-- Utility neutrality: if a profile `H'` of sets of available goods is obtained from `H` by
relabelling the goods by `π`, every agent receives the same value at both profiles. Agents are not
relabelled. -/
def IsUtilityNeutral (q p : ℝ) (M : (I → Finset Good) → Alloc G I) : Prop :=
  ∀ (H H' : I → Finset Good) (π : Equiv.Perm ↥G), (∀ i, H i ⊆ G) → (∀ i, H' i ⊆ G) →
    (∀ i (g : ↥G), (π g : Good) ∈ H' i ↔ (g : Good) ∈ H i) →
      ∀ i, bundleValue (bivaluedWeight q p H') i (bundle (M H') i) =
        bundleValue (bivaluedWeight q p H) i (bundle (M H) i)

/-! ### Impossibility above the threshold -/

/-- Two pairs of sets of available goods with the same sizes and overlap differ by a relabelling
of the goods. -/
private theorem exists_perm_of_card_eq {S X P Q : Finset Good} (hS : S ⊆ G) (hX : X ⊆ G)
    (hP : P ⊆ G) (hQ : Q ⊆ G) (hSP : S.card = P.card) (hXQ : X.card = Q.card)
    (hcap : (S ∩ X).card = (P ∩ Q).card) :
    ∃ π : Equiv.Perm ↥G, ∀ g : ↥G,
      ((π g : Good) ∈ P ↔ (g : Good) ∈ S) ∧ ((π g : Good) ∈ Q ↔ (g : Good) ∈ X) := by
  have fibre : ∀ U V : Finset Good, U ⊆ G → V ⊆ G → ∀ c : Bool × Bool,
      Fintype.card {g : ↥G // (decide ((g : Good) ∈ U), decide ((g : Good) ∈ V)) = c} =
        bif c.1 then bif c.2 then (U ∩ V).card else U.card - (U ∩ V).card
        else bif c.2 then V.card - (U ∩ V).card
        else G.card - (U.card + V.card - (U ∩ V).card) := by
    intro U V hU hV c
    have coe : ∀ (pred : Good → Prop) [DecidablePred pred] (T : Finset Good),
        (∀ x, x ∈ T ↔ x ∈ G ∧ pred x) →
          (Finset.univ.filter fun g : ↥G ↦ pred g).card = T.card := by
      intro pred _ T hT
      refine Finset.card_bij (fun g _ ↦ (g : Good)) (fun g hg ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
      · exact (hT _).2 ⟨g.2, (Finset.mem_filter.1 hg).2⟩
      · obtain ⟨hxG, hx⟩ := (hT x).1 hx
        exact ⟨⟨x, hxG⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hUV := Finset.card_union_add_card_inter U V
    have hsdiff : ∀ A B : Finset Good, (A \ B).card = A.card - (A ∩ B).card := fun A B ↦ by
      rw [Finset.card_sdiff, Finset.inter_comm]
    rw [Fintype.card_subtype]
    obtain ⟨c, d⟩ := c
    simp only [Prod.mk.injEq]
    cases c <;> cases d <;> simp only [Bool.cond_true, Bool.cond_false, decide_eq_true_eq,
      decide_eq_false_iff_not]
    · rw [coe (fun x ↦ x ∉ U ∧ x ∉ V) (G \ (U ∪ V)) fun x ↦ by
          rw [Finset.mem_sdiff, Finset.mem_union, not_or],
        Finset.card_sdiff_of_subset (Finset.union_subset hU hV)]
      omega
    · rw [coe (fun x ↦ x ∉ U ∧ x ∈ V) (V \ U) fun x ↦ by
          rw [Finset.mem_sdiff, and_comm]
          exact ⟨fun h ↦ ⟨hV h.2, h⟩, fun h ↦ h.2⟩,
        hsdiff, Finset.inter_comm]
    · rw [coe (fun x ↦ x ∈ U ∧ x ∉ V) (U \ V) fun x ↦ by
          rw [Finset.mem_sdiff]
          exact ⟨fun h ↦ ⟨hU h.1, h⟩, fun h ↦ h.2⟩,
        hsdiff]
    · rw [coe (fun x ↦ x ∈ U ∧ x ∈ V) (U ∩ V) fun x ↦ by
          rw [Finset.mem_inter]
          exact ⟨fun h ↦ ⟨hU h.1, h⟩, fun h ↦ h.2⟩]
  have equiv : ∀ c : Bool × Bool,
      {g : ↥G // (decide ((g : Good) ∈ S), decide ((g : Good) ∈ X)) = c} ≃
        {g : ↥G // (decide ((g : Good) ∈ P), decide ((g : Good) ∈ Q)) = c} := fun c ↦
    Fintype.equivOfCardEq (by rw [fibre S X hS hX, fibre P Q hP hQ, hSP, hXQ, hcap])
  refine ⟨Equiv.ofFiberEquiv equiv, fun g ↦ ?_⟩
  have h := Prod.ext_iff.1 (Equiv.ofFiberEquiv_map equiv g)
  simp only [decide_eq_decide] at h
  exact h

/-- **Neutrality impossibility.** For two agents, `2 * k` goods and `k * q < (k - 1) * p`, no
truthful rule that is EF1 and Pareto efficient at every profile is utility neutral. -/
theorem not_isUtilityNeutral_of_isTruthfulRule [Fintype I] (hI : Fintype.card I = 2) {k : ℕ}
    (hG : G.card = 2 * k) {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    (hk : (k : ℝ) * q < ((k : ℝ) - 1) * p)
    {M : (I → Finset Good) → Alloc G I} (hIC : IsTruthfulRule q p M)
    (hEF1 : ∀ H, IsEF1 G (bivaluedWeight q p H) (M H))
    (hPO : ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) :
    ¬ IsUtilityNeutral q p M := by
  intro hN
  have ha' : 0 < p - q := sub_pos.2 hqp
  have hk2 : 2 ≤ k := by
    by_contra h
    have : (k : ℝ) ≤ 1 := mod_cast (by omega : k ≤ 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hI)
  have cover : ∀ i, i = a ∨ i = b := fun i ↦ by
    have := huniv ▸ Finset.mem_univ i
    simpa using this
  have total : ∀ A : Alloc G I, (bundle A a).card + (bundle A b).card = 2 * k := fun A ↦ by
    rw [← hG, ← sum_card_bundle A, huniv, Finset.sum_pair hab]
  -- EF1 at the empty profile balances the quotas, and quota rigidity propagates them.
  have balanced : ∀ H i, (bundle (M H) i).card = k := by
    have hE : ∀ i j, (bundle (M fun _ ↦ ∅) j).card ≤ (bundle (M fun _ ↦ ∅) i).card + 1 := by
      intro i j
      obtain h | h := (bundle (M fun _ ↦ ∅) j).eq_empty_or_nonempty
      · simp [h]
      obtain ⟨g, hg, hle⟩ := isEF1_iff.1 (hEF1 fun _ ↦ ∅) i j h
      simp only [bundleValue_bivaluedWeight, Finset.inter_empty, Finset.card_empty,
        Nat.cast_zero, mul_zero, add_zero] at hle
      have hR : (((bundle (M fun _ ↦ ∅) j).erase g).card : ℝ) ≤ (bundle (M fun _ ↦ ∅) i).card :=
        le_of_mul_le_mul_left hle hq
      have : ((bundle (M fun _ ↦ ∅) j).erase g).card ≤ (bundle (M fun _ ↦ ∅) i).card := by
        exact_mod_cast hR
      rw [Finset.card_erase_of_mem hg] at this
      omega
    intro H i
    rw [card_bundle_eq_of_isTruthfulRule hI hq hqp hIC hPO H (fun _ ↦ ∅) i]
    have := hE a b
    have := hE b a
    have := total (M fun _ ↦ ∅)
    obtain rfl | rfl := cover i <;> omega
  -- A bundle of `k` goods worth `k * p` to a set of `k` goods is that set.
  have exact : ∀ (B U : Finset Good), B.card = k → U.card = k →
      (k : ℝ) * p ≤ q * B.card + (p - q) * (B ∩ U).card → B = U := by
    intro B U hB hU h
    have hge : k ≤ (B ∩ U).card := by
      by_contra hlt
      have : ((B ∩ U).card : ℝ) + 1 ≤ k := mod_cast Nat.succ_le_of_lt (not_le.1 hlt)
      rw [hB] at h
      nlinarith [mul_le_mul_of_nonneg_left this ha'.le]
    have h1 : B ∩ U = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h1) (by omega)
  obtain ⟨X, hXG, hX⟩ := Finset.exists_subset_card_eq (show k ≤ G.card by omega)
  set pr : Finset Good → Finset Good → I → Finset Good :=
    fun P Q i ↦ if i = a then P else Q with hpr
  have pr_a : ∀ P Q, pr P Q a = P := fun P Q ↦ ite_eq_left rfl
  have pr_b : ∀ P Q, pr P Q b = Q := fun P Q ↦ ite_eq_right hab.symm
  have pr_sub : ∀ P Q, P ⊆ G → Q ⊆ G → ∀ i, pr P Q i ⊆ G := fun P Q hP hQ i ↦ by
    obtain rfl | rfl := cover i
    · exact (pr_a P Q).symm ▸ hP
    · exact (pr_b P Q).symm ▸ hQ
  have update_a : ∀ P Q P', Function.update (pr P Q) a P' = pr P' Q := fun P Q P' ↦ by
    funext i
    obtain rfl | rfl := cover i
    · rw [Function.update_self, pr_a]
    · rw [Function.update_of_ne hab.symm, pr_b, pr_b]
  have update_b : ∀ P Q Q', Function.update (pr P Q) b Q' = pr P Q' := fun P Q Q' ↦ by
    funext i
    obtain rfl | rfl := cover i
    · rw [Function.update_of_ne hab, pr_a, pr_a]
    · rw [Function.update_self, pr_b]
  -- The complement of one agent's bundle is the other's.
  have compl : ∀ H, bundle (M H) b = G \ bundle (M H) a := by
    intro H
    refine Finset.eq_of_subset_of_card_le (fun g hg ↦ Finset.mem_sdiff.2
      ⟨bundle_subset _ _ hg, fun h ↦ Finset.disjoint_left.1 (disjoint_bundle _ hab) h hg⟩) ?_
    rw [Finset.card_sdiff_of_subset (bundle_subset _ _), balanced, balanced, hG]
    omega
  set S := bundle (M (pr X X)) a with hS
  have hSG : S ⊆ G := bundle_subset _ _
  have hScard : S.card = k := balanced _ _
  have hT : bundle (M (pr X X)) b = G \ S := compl _
  have hTcard : (G \ S).card = k := hT ▸ balanced _ _
  set r := (S ∩ X).card with hr
  have hXS : (X ∩ S).card = r := by rw [Finset.inter_comm]
  have hTX : ((G \ S) ∩ X).card = k - r := by
    have : (G \ S) ∩ X = X \ S := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hXG h.1, h.2⟩, h.1⟩⟩
    rw [this, Finset.card_sdiff, hX, ← hr]
  -- EF1 gives each agent at least one of the commonly reported goods.
  have share : ∀ i j : I, i ≠ j → (bundle (M (pr X X)) j ∩ X).card ≠ k := by
    intro i j hij h
    have hj : (bundle (M (pr X X)) j).card = k := balanced _ _
    have hsub : bundle (M (pr X X)) j = X := by
      have h1 : bundle (M (pr X X)) j ∩ X = X :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_right.1 h1) (by omega)).symm
    have hiX : (bundle (M (pr X X)) i ∩ X).card = 0 := by
      have hdisj : Disjoint (bundle (M (pr X X)) i) (bundle (M (pr X X)) j) :=
        disjoint_bundle _ hij
      rw [hsub] at hdisj
      rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty]
    obtain ⟨g, hg, hle⟩ := isEF1_iff.1 (hEF1 (pr X X)) i j (Finset.card_pos.1 (by omega))
    have hi : pr X X i = X := by simp [hpr]
    have herase : (bundle (M (pr X X)) j).erase g ∩ X = (bundle (M (pr X X)) j).erase g :=
      Finset.inter_eq_left.2 ((Finset.erase_subset _ _).trans hsub.le)
    rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, hi, herase, hiX,
      Finset.card_erase_of_mem hg, hj, balanced, Nat.cast_sub (by omega), Nat.cast_one,
      Nat.cast_zero] at hle
    nlinarith
  have hrk : r < k := lt_of_le_of_ne
    (hr ▸ (Finset.card_le_card Finset.inter_subset_right).trans hX.le) (share b a hab.symm)
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ share a b hab (by rw [hT, hTX, h0, Nat.sub_zero])
  -- Each agent can secure its bundle at `(X, X)` by reporting it.
  have secure_a : bundle (M (pr S X)) a = S := by
    have h := (isTruthfulRule_iff q p M).1 hIC (pr S X) a X
    rw [update_a, ← hS, bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, pr_a,
      Finset.inter_self, hScard] at h
    exact exact _ _ (balanced _ _) hScard (le_trans (le_of_eq (by ring)) h)
  have secure_b : bundle (M (pr X (G \ S))) b = G \ S := by
    have h := (isTruthfulRule_iff q p M).1 hIC (pr X (G \ S)) b X
    rw [update_b, hT, bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, pr_b,
      Finset.inter_self, hTcard] at h
    exact exact _ _ (balanced _ _) hTcard (le_trans (le_of_eq (by ring)) h)
  -- Neutrality transports these two bundles to all profiles with the same overlap.
  have transport : ∀ (P Q P' Q' : Finset Good), P ⊆ G → Q ⊆ G → P' ⊆ G → Q' ⊆ G →
      P.card = P'.card → Q.card = Q'.card → (P ∩ Q).card = (P' ∩ Q').card → ∀ i,
      bundleValue (bivaluedWeight q p (pr P' Q')) i (bundle (M (pr P' Q')) i) =
        bundleValue (bivaluedWeight q p (pr P Q)) i (bundle (M (pr P Q)) i) := by
    intro P Q P' Q' hP hQ hP' hQ' h1 h2 h3 i
    obtain ⟨π, hπ⟩ := exists_perm_of_card_eq hP hQ hP' hQ' h1 h2 h3
    refine hN _ _ π (pr_sub P Q hP hQ) (pr_sub P' Q' hP' hQ') (fun j g ↦ ?_) i
    obtain rfl | rfl := cover j
    · rw [pr_a, pr_a]
      exact (hπ g).1
    · rw [pr_b, pr_b]
      exact (hπ g).2
  have factA : ∀ P Q : Finset Good, P ⊆ G → Q ⊆ G → P.card = k → Q.card = k →
      (P ∩ Q).card = r → bundle (M (pr P Q)) a = P := by
    intro P Q hP hQ hPk hQk hPQ
    have h := transport S X P Q hSG hXG hP hQ (hScard.trans hPk.symm) (hX.trans hQk.symm)
      (hr.symm.trans hPQ.symm) a
    rw [secure_a, bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, pr_a, pr_a,
      Finset.inter_self, hScard] at h
    exact exact _ _ (balanced _ _) hPk (le_of_eq_of_le (by ring) h.ge)
  have factB : ∀ P Q : Finset Good, P ⊆ G → Q ⊆ G → P.card = k → Q.card = k →
      (P ∩ Q).card = k - r → bundle (M (pr P Q)) b = Q := by
    intro P Q hP hQ hPk hQk hPQ
    have hXT : (X ∩ (G \ S)).card = (P ∩ Q).card := by rw [Finset.inter_comm, hTX, hPQ]
    have h := transport X (G \ S) P Q hXG Finset.sdiff_subset hP hQ (hX.trans hPk.symm)
      (hTcard.trans hQk.symm) hXT b
    rw [secure_b, bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, pr_b, pr_b,
      Finset.inter_self, hTcard] at h
    exact exact _ _ (balanced _ _) hQk (le_of_eq_of_le (by ring) h.ge)
  -- A profitable misreport: mix `j` goods from `A`, all of `B` and `k - 2 * j` goods from `C`.
  have mix : ∀ (j : ℕ) (A B C : Finset Good), 2 * j ≤ k → j ≤ A.card → B.card = j →
      k - 2 * j ≤ C.card → Disjoint A B → Disjoint A C → Disjoint B C →
      ∃ A' ⊆ A, ∃ C' ⊆ C, A'.card = j ∧ (A' ∪ B ∪ C').card = k ∧ Disjoint A' (B ∪ C') := by
    intro j A B C h2j hA hB hC hAB hAC hBC
    obtain ⟨A', hA', hA'c⟩ := Finset.exists_subset_card_eq hA
    obtain ⟨C', hC', hC'c⟩ := Finset.exists_subset_card_eq hC
    have d1 : Disjoint A' B := Finset.disjoint_of_subset_left hA' hAB
    have d2 : Disjoint (A' ∪ B) C' := Finset.disjoint_union_left.2
      ⟨Finset.disjoint_of_subset_left hA' (Finset.disjoint_of_subset_right hC' hAC),
        Finset.disjoint_of_subset_right hC' hBC⟩
    refine ⟨A', hA', C', hC', hA'c, ?_, Finset.disjoint_union_right.2
      ⟨d1, Finset.disjoint_of_subset_left hA' (Finset.disjoint_of_subset_right hC' hAC)⟩⟩
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hA'c, hB, hC'c]
    omega
  have hSX_compl : (S \ X).card = k - r := by rw [Finset.card_sdiff, hXS, hScard]
  have hXS_compl : (X \ S).card = k - r := by rw [Finset.card_sdiff, ← hr, hX]
  have hXc : (G \ X).card = k := by rw [Finset.card_sdiff_of_subset hXG, hG, hX]; omega
  obtain hle | hlt := le_or_gt (2 * r) k
  · -- The first agent deviates at `(S, G \ X)`.
    have hSXc : (S ∩ (G \ X)).card = k - r := by
      rw [← hSX_compl]
      congr 1
      ext g
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hSG h.1, h.2⟩⟩
    have hb := factB S (G \ X) hSG Finset.sdiff_subset hScard hXc hSXc
    have haX : bundle (M (pr S (G \ X))) a = X := by
      refine Finset.eq_of_subset_of_card_le (fun g hg ↦ ?_) (by rw [balanced, hX])
      by_contra hgX
      have hgb : g ∈ bundle (M (pr S (G \ X))) b := by
        rw [hb]
        exact Finset.mem_sdiff.2 ⟨bundle_subset _ _ hg, hgX⟩
      exact Finset.disjoint_left.1 (disjoint_bundle (M (pr S (G \ X))) hab) hg hgb
    obtain ⟨A', hA', C', hC', hA'c, hcard, hdisj⟩ := mix r (S \ X) (S ∩ X) (X \ S) hle
      (by omega) hr.symm (by omega)
      (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.sdiff_disjoint)
      (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint)
      (Finset.disjoint_of_subset_left Finset.inter_subset_left Finset.disjoint_sdiff)
    set P := A' ∪ (S ∩ X) ∪ C' with hPdef
    have hPG : P ⊆ G := Finset.union_subset (Finset.union_subset
      (hA'.trans (Finset.sdiff_subset.trans hSG)) (Finset.inter_subset_left.trans hSG))
      (hC'.trans (Finset.sdiff_subset.trans hXG))
    have hPXc : P ∩ (G \ X) = A' := by
      ext g
      simp only [hPdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨(h | h) | h, -, hgX⟩
        · exact h
        · exact absurd h.2 hgX
        · exact absurd (Finset.mem_sdiff.1 (hC' h)).1 hgX
      · intro h
        obtain ⟨hgS, hgX⟩ := Finset.mem_sdiff.1 (hA' h)
        exact ⟨Or.inl (Or.inl h), hSG hgS, hgX⟩
    have hPS : 2 * r ≤ (P ∩ S).card := by
      have hsub : A' ∪ (S ∩ X) ⊆ P ∩ S := by
        refine Finset.subset_inter Finset.subset_union_left (Finset.union_subset
          (hA'.trans Finset.sdiff_subset) Finset.inter_subset_left)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.subset_union_left
        hdisj), hA'c, ← hr] at this
      omega
    have hPa := factA P (G \ X) hPG Finset.sdiff_subset hcard hXc (by rw [hPXc, hA'c])
    have h := (isTruthfulRule_iff q p M).1 hIC (pr S (G \ X)) a P
    rw [update_a, hPa, haX, bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, pr_a,
      hcard, hX, hXS] at h
    have : (2 * r : ℝ) ≤ (P ∩ S).card := mod_cast hPS
    have : (0 : ℝ) < r := mod_cast hr0
    nlinarith
  · -- The second agent deviates at `(S, X)`.
    have hTXcap : (X ∩ (G \ S)).card = k - r := by rw [Finset.inter_comm, hTX]
    have hbT : bundle (M (pr S X)) b = G \ S := by rw [compl, secure_a]
    obtain ⟨A', hA', C', hC', hA'c, hcard, hdisj⟩ := mix (k - r) (S ∩ X) ((G \ S) ∩ X)
      ((G \ S) \ X) (by omega) (by rw [← hr]; omega) hTX
      (by rw [Finset.card_sdiff, Finset.inter_comm, hTX, hTcard]; omega)
      (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left Finset.disjoint_sdiff))
      (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff))
      (Finset.disjoint_of_subset_left Finset.inter_subset_right Finset.disjoint_sdiff)
    set Q := A' ∪ ((G \ S) ∩ X) ∪ C' with hQdef
    have hQG : Q ⊆ G := Finset.union_subset (Finset.union_subset
      (hA'.trans (Finset.inter_subset_left.trans hSG))
      (Finset.inter_subset_left.trans Finset.sdiff_subset))
      (hC'.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
    have hSQ : S ∩ Q = A' := by
      ext g
      simp only [hQdef, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hgS, (h | h) | h⟩
        · exact h
        · exact absurd hgS (Finset.mem_sdiff.1 h.1).2
        · exact absurd hgS (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (hC' h)).1).2
      · intro h
        exact ⟨(Finset.mem_inter.1 (hA' h)).1, Or.inl (Or.inl h)⟩
    have hQX : 2 * (k - r) ≤ (Q ∩ X).card := by
      have hsub : A' ∪ ((G \ S) ∩ X) ⊆ Q ∩ X := by
        refine Finset.subset_inter Finset.subset_union_left (Finset.union_subset
          (hA'.trans Finset.inter_subset_right) Finset.inter_subset_right)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.subset_union_left
        hdisj), hA'c, hTX] at this
      omega
    have hQb := factB S Q hSG hQG hScard hcard (by rw [hSQ, hA'c])
    have h := (isTruthfulRule_iff q p M).1 hIC (pr S X) b Q
    rw [update_b, hQb, hbT, bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, pr_b,
      hcard, hTcard, hTX] at h
    have : (2 * (k - r : ℕ) : ℝ) ≤ (Q ∩ X).card := mod_cast hQX
    have : (0 : ℝ) < (k - r : ℕ) := mod_cast Nat.sub_pos_of_lt hrk
    nlinarith

/-! ### Neutral rules below the threshold -/

/-- The rank of the neutral priority rule: among goods of score `1`, those reported by both agents
precede those reported by neither. -/
def commonFirstRank {n : ℕ} (e : ↥G ≃ Fin n) : Bool × ↥G ↪ ℕ where
  toFun x := if x.1 then (e x.2 : ℕ) else n + (e x.2 : ℕ)
  inj' := by
    rintro ⟨c, g⟩ ⟨d, h⟩ hgh
    have hg := (e g).2
    have hh := (e h).2
    have h' : (if c then (e g : ℕ) else n + (e g : ℕ)) =
        if d then (e h : ℕ) else n + (e h : ℕ) := hgh
    have key : c = d ∧ (e g : ℕ) = e h := by
      cases c <;> cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' <;>
        first | exact ⟨rfl, by omega⟩ | (exfalso; omega)
    rw [key.1, e.injective (Fin.ext key.2)]

/-- The number of highly valued goods under the common-first rule depends only on how many goods
each agent reports, alone or in common. -/
private theorem highCount_commonFirst {a b : I} (hab : a ≠ b) {n : ℕ} (e : ↥G ≃ Fin n) (k : ℕ)
    (H : I → Finset Good) :
    let U := Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H a ∧ (g : Good) ∉ H b
    let A := Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H a
    let B := Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b
    let V := Finset.univ.filter fun g : ↥G ↦ (g : Good) ∉ H a ∧ (g : Good) ∈ H b
    highCount H (priorityRule a b (commonFirstRank e) k H) a = min k A.card ∧
      highCount H (priorityRule a b (commonFirstRank e) k H) b +
          (min k A.card - min k U.card) + (min k n - min k (n - V.card)) = B.card := by
  intro U A B V
  set κ := priorityKey a b (commonFirstRank e) H with hκ
  set S := topPriority κ k with hS
  have inj : Function.Injective κ := priorityKey_injective a b _ H
  have lt_iff : ∀ x y : ↥G, κ y < κ x ↔
      priorityScore a b H y < priorityScore a b H x ∨
        priorityScore a b H y = priorityScore a b H x ∧
          commonFirstRank e (decide ((y : Good) ∈ H b), y) <
            commonFirstRank e (decide ((x : Good) ∈ H b), x) := fun x y ↦
    Prod.Lex.toLex_lt_toLex
  have rank_t : ∀ g : ↥G, commonFirstRank e (true, g) = (e g : ℕ) := fun _ ↦ rfl
  have rank_f : ∀ g : ↥G, commonFirstRank e (false, g) = n + (e g : ℕ) := fun _ ↦ rfl
  have lowerU : ∀ x ∈ U, ∀ y, κ y < κ x → y ∈ U := by
    intro x hx y h
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [lt_iff] at h
    by_cases ha : (y : Good) ∈ H a <;> by_cases hb : (y : Good) ∈ H b <;>
      simp [priorityScore, ha, hb, hx.1, hx.2] at h ⊢
  have lowerA : ∀ x ∈ A, ∀ y, κ y < κ x → y ∈ A := by
    intro x hx y h
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [lt_iff] at h
    by_contra ha
    have := (e x).2
    by_cases hb : (y : Good) ∈ H b <;> by_cases hxb : (x : Good) ∈ H b <;>
      simp [priorityScore, ha, hb, hx, hxb, rank_t, rank_f] at h
    omega
  have lowerV : ∀ x ∈ Vᶜ, ∀ y, κ y < κ x → y ∈ Vᶜ := by
    intro x hx y h
    simp only [V, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [lt_iff] at h
    rintro ⟨ha, hb⟩
    by_cases hxa : (x : Good) ∈ H a <;> by_cases hxb : (x : Good) ∈ H b <;>
      simp [priorityScore, ha, hb, hxa, hxb] at h hx
  have cU : (S ∩ U).card = min k U.card := card_topPriority_inter inj lowerU
  have cA : (S ∩ A).card = min k A.card := card_topPriority_inter inj lowerA
  have cV : (S ∩ Vᶜ).card = min k (n - V.card) := by
    rw [card_topPriority_inter inj lowerV, Finset.card_compl, Fintype.card_congr e,
      Fintype.card_fin]
  have cS : S.card = min k n := by
    rw [hS, card_topPriority inj, Fintype.card_congr e, Fintype.card_fin]
  have split : (S ∩ B).card + (S ∩ U).card + (S ∩ Vᶜ).card = (S ∩ A).card + S.card := by
    simp only [U, A, B, V, Finset.inter_filter, Finset.inter_univ, Finset.compl_filter,
      Finset.card_filter, Finset.card_eq_sum_ones S, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases ha : (g : Good) ∈ H a <;> by_cases hb : (g : Good) ∈ H b <;> simp [ha, hb]
  have hrule : priorityRule a b (commonFirstRank e) k H = fun g ↦ if g ∈ S then a else b := rfl
  have countA : highCount H (priorityRule a b (commonFirstRank e) k H) a = (S ∩ A).card := by
    rw [hrule, highCount_eq_card_filter]
    congr 1
    ext g
    by_cases h : g ∈ S <;> simp [A, h, hab.symm]
  have countB : highCount H (priorityRule a b (commonFirstRank e) k H) b + (S ∩ B).card =
      B.card := by
    have : highCount H (priorityRule a b (commonFirstRank e) k H) b = (B \ S).card := by
      rw [hrule, highCount_eq_card_filter]
      congr 1
      ext g
      by_cases h : g ∈ S <;> simp [B, h, hab]
    rw [this, Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  have mono : (S ∩ U).card ≤ (S ∩ A).card := by
    refine Finset.card_le_card (Finset.inter_subset_inter_left fun g hg ↦ ?_)
    simp only [U, A, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.1
  have mono' : (S ∩ Vᶜ).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  refine ⟨countA.trans cA, ?_⟩
  omega

/-- For two agents, `2 * k` goods and `(k - 1) * p ≤ k * q`, the common-first priority rule with
quota `k` is truthful, EF1, Pareto efficient and utility neutral. -/
theorem exists_neutral_rule_of_le [Fintype I] (hI : Fintype.card I = 2) {k : ℕ}
    (hG : G.card = 2 * k) {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    (hk : ((k : ℝ) - 1) * p ≤ k * q) :
    ∃ M : (I → Finset Good) → Alloc G I, IsTruthfulRule q p M ∧
      (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) ∧
      IsUtilityNeutral q p M := by
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hI)
  have cover : ∀ i, i = a ∨ i = b := fun i ↦ by
    have := huniv ▸ Finset.mem_univ i
    simpa using this
  have e : ↥G ≃ Fin (2 * k) := Finset.equivFinOfCardEq hG
  set M := priorityRule a b (commonFirstRank e) k with hM
  have sizes : ∀ H i, (bundle (M H) i).card = k := by
    intro H i
    have h := card_bundle_priorityRule hab (commonFirstRank e) k H
    obtain rfl | rfl := cover i
    · rw [hM, h.1]
      omega
    · rw [hM, h.2]
      omega
  refine ⟨M, isTruthfulRule_priorityRule hab _ _ cover hqp.le,
    fun H ↦ isEF1_bivaluedWeight_of_card_eq hqp.le hk H (sizes H),
    fun H ↦ isParetoEfficient_priorityRule hab _ _ H cover hq hqp, ?_⟩
  intro H H' π _ _ hπ i
  have count : ∀ (P Q : ↥G → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ g, Q (π g) ↔ P g) → (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
    intro P Q _ _ h
    exact (Finset.card_equiv π fun g ↦ by simp [h]).symm
  have cA := count (fun g ↦ (g : Good) ∈ H a) (fun g ↦ (g : Good) ∈ H' a) (hπ a)
  have cB := count (fun g ↦ (g : Good) ∈ H b) (fun g ↦ (g : Good) ∈ H' b) (hπ b)
  have cU := count (fun g ↦ (g : Good) ∈ H a ∧ (g : Good) ∉ H b)
    (fun g ↦ (g : Good) ∈ H' a ∧ (g : Good) ∉ H' b) fun g ↦ and_congr (hπ a g) (not_congr (hπ b g))
  have cV := count (fun g ↦ (g : Good) ∉ H a ∧ (g : Good) ∈ H b)
    (fun g ↦ (g : Good) ∉ H' a ∧ (g : Good) ∈ H' b) fun g ↦ and_congr (not_congr (hπ a g)) (hπ b g)
  have h := highCount_commonFirst hab e k H
  have h' := highCount_commonFirst hab e k H'
  simp only [← hM] at h h'
  rw [cA, cB, cU, cV] at h'
  have hhigh : highCount H' (M H') i = highCount H (M H) i := by
    obtain rfl | rfl := cover i
    · rw [h.1, h'.1]
    · have h2 := h.2
      have h2' := h'.2
      omega
  simp only [highCount] at hhigh
  rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, sizes, sizes, hhigh]

/-- **The neutrality threshold for two agents and `2 * k` goods.** A truthful, EF1, Pareto
efficient and utility-neutral rule exists exactly when `(k - 1) * p ≤ k * q`. -/
theorem exists_neutral_rule_iff [Fintype I] (hI : Fintype.card I = 2) {k : ℕ}
    (hG : G.card = 2 * k) {q p : ℝ} (hq : 0 < q) (hqp : q < p) :
    (∃ M : (I → Finset Good) → Alloc G I, IsTruthfulRule q p M ∧
      (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) ∧
      IsUtilityNeutral q p M) ↔ ((k : ℝ) - 1) * p ≤ k * q := by
  constructor
  · rintro ⟨M, hIC, hEF1, hPO, hN⟩
    by_contra h
    exact not_isUtilityNeutral_of_isTruthfulRule hI hG hq hqp (not_le.1 h) hIC hEF1 hPO hN
  · exact exists_neutral_rule_of_le hI hG hq hqp

/-- For four goods the threshold is `p ≤ 2 * q`. -/
theorem exists_neutral_rule_iff_two_four [Fintype I] (hI : Fintype.card I = 2) (hG : G.card = 4)
    {q p : ℝ} (hq : 0 < q) (hqp : q < p) :
    (∃ M : (I → Finset Good) → Alloc G I, IsTruthfulRule q p M ∧
      (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) ∧
      IsUtilityNeutral q p M) ↔ p ≤ 2 * q := by
  rw [exists_neutral_rule_iff hI (k := 2) hG hq hqp]
  norm_num

end MathEconLib.FairDivision
