/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.Bivalued
public import MathEconLib.GameTheory.Strategic.OutcomeIncentives

/-!
# Truthful allocation rules without transfers

A transfer-free rule `M` maps the reported sets of highly valued goods to an allocation. It is the
outcome function of an `OutcomeGame` whose actions are reports, and `IsTruthfulRule` asks that
truthful reporting be dominant in that game under the bundle-value comparisons at the true
report profile, via `OutcomeGame.IsDominantStrategyWith`.

For two agents, truthfulness and Pareto efficiency at every report profile force each agent's
number of goods to be the same at every profile (`card_bundle_eq_of_isTruthfulRule`). No
envy-freeness or anonymity is assumed. The argument first shows that an agent facing an opponent
who reports no highly valued good always receives the same number of goods. Truthfulness then
squeezes every other profile between those values. Consequently the truthful efficient two-agent
rules are the same for all prices with `0 < q < p`.

## Main definitions

* `reportGame M`: the revelation game of the rule `M`.
* `IsTruthfulRule q p M`: dominant-strategy incentive compatibility of `M` at prices `q` and `p`.

## Main statements

* `isTruthfulRule_iff`: the familiar unilateral misreport inequalities.
* `IsTruthfulRule.card_bundle_le_report_empty`: reporting nothing maximizes an agent's own count.
* `card_bundle_eq_of_isTruthfulRule`: two-agent quota rigidity.
* `isTruthfulRule_congr_of_isParetoEfficient`: for efficient two-agent rules, truthfulness does
  not depend on the prices.

## Tags

strategyproofness, fair division, mechanism design without money, quota
-/

@[expose] public section

namespace MathEconLib.FairDivision

open GameTheory Welfare

variable {I Good : Type*} [DecidableEq I] [DecidableEq Good] {G : Finset Good}

/-- The direct revelation game of a transfer-free rule: each agent reports a set of highly valued
goods, and the outcome is the allocation chosen by the rule. -/
def reportGame (M : (I → Finset Good) → Alloc G I) :
    OutcomeGame I (fun _ ↦ Finset Good) (Alloc G I) :=
  ⟨M⟩

/-- The rule `M` is dominant-strategy incentive compatible for bi-valued valuations at prices `q`
and `p`: truthful reporting is dominant in `reportGame M`. -/
def IsTruthfulRule (q p : ℝ) (M : (I → Finset Good) → Alloc G I) : Prop :=
  (reportGame M).IsDominantStrategyWith
    (fun i H ↦ (valuePreference (bivaluedWeight q p H) i).le) fun _ report ↦ report

omit [DecidableEq I] in
private theorem bundleValue_bivaluedWeight_congr (q p : ℝ) {H H' : I → Finset Good} {i : I}
    (h : H i = H' i) (B : Finset Good) :
    bundleValue (bivaluedWeight q p H) i B = bundleValue (bivaluedWeight q p H') i B := by
  simp only [bundleValue, bivaluedWeight, h]

/-- A rule is truthful exactly when no agent gains by changing its own report. -/
theorem isTruthfulRule_iff (q p : ℝ) (M : (I → Finset Good) → Alloc G I) :
    IsTruthfulRule q p M ↔ ∀ H i report,
      bundleValue (bivaluedWeight q p H) i (bundle (M (Function.update H i report)) i) ≤
        bundleValue (bivaluedWeight q p H) i (bundle (M H) i) := by
  rw [IsTruthfulRule, OutcomeGame.isDominantStrategyWith_iff]
  constructor
  · intro h H i report
    have := h H i (Function.update H i report)
    simpa only [reportGame, valuePreference_le_iff, Function.update_idem,
      Function.update_eq_self] using this
  · intro h θ i a
    have := h (Function.update a i (θ i)) i (a i)
    simp only [Function.update_idem, Function.update_eq_self] at this
    simpa only [reportGame, valuePreference_le_iff,
      bundleValue_bivaluedWeight_congr q p (Function.update_self i (θ i) a)] using this

/-- Reporting no highly valued good gives a truthful agent as many goods as any report. -/
theorem IsTruthfulRule.card_bundle_le_report_empty {q p : ℝ} (hq : 0 < q)
    {M : (I → Finset Good) → Alloc G I} (hIC : IsTruthfulRule q p M) (H : I → Finset Good)
    (i : I) : (bundle (M H) i).card ≤ (bundle (M (Function.update H i ∅)) i).card := by
  have h := (isTruthfulRule_iff q p M).1 hIC (Function.update H i ∅) i (H i)
  simp only [Function.update_idem, Function.update_eq_self, bundleValue_bivaluedWeight,
    Function.update_self, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
    add_zero] at h
  exact_mod_cast le_of_mul_le_mul_left h hq

/-! ### Two-agent quota rigidity -/

/-- A menu facing an opponent with no highly valued good: if `f` only offers available goods,
always gives as many highly valued goods as its size allows, is truthful, and gives the most goods
to the empty report, then every report receives the same number of goods. -/
private theorem card_const_of_menu {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    (f : Finset Good → Finset Good) (hsub : ∀ T, f T ⊆ G)
    (hpo : ∀ T, (f T ∩ T).card = min (T ∩ G).card (f T).card)
    (hic : ∀ T T', q * (f T').card + (p - q) * (f T' ∩ T).card ≤
      q * (f T).card + (p - q) * (f T ∩ T).card)
    (hmax : ∀ T, (f T).card ≤ (f ∅).card) (T : Finset Good) : (f T).card = (f ∅).card := by
  have hp : 0 < p := hq.trans hqp
  have ha : 0 < p - q := sub_pos.2 hqp
  -- Every offered bundle is what its own report receives.
  have self : ∀ T, f (f T) = f T := by
    intro T
    set U := f T with hU
    have hUG : U ⊆ G := hsub T
    have h1 := hic U T
    rw [← hU, Finset.inter_self] at h1
    have h2 := hic T U
    rw [← hU] at h2
    have hcount : (f U ∩ U).card + (U ∩ T).card ≤ (f U ∩ T).card + U.card := by
      have hsubset : f U ∩ U ⊆ (f U ∩ T) ∪ (U \ T) := fun g hg ↦ by
        rw [Finset.mem_inter] at hg
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h : g ∈ T
        · exact Or.inl ⟨hg.1, h⟩
        · exact Or.inr ⟨hg.2, h⟩
      have := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
      have := Finset.card_sdiff_add_card_inter U T
      omega
    have hcount' : ((f U ∩ U).card : ℝ) + (U ∩ T).card ≤ (f U ∩ T).card + U.card := mod_cast hcount
    have hval : q * (f U).card + (p - q) * (f U ∩ U).card = p * U.card := by
      nlinarith [mul_le_mul_of_nonneg_left hcount' ha.le]
    have hover := hpo U
    rw [Finset.inter_eq_left.2 hUG] at hover
    obtain hle | hlt := le_or_gt U.card (f U).card
    · rw [min_eq_left hle] at hover
      rw [hover] at hval
      have hcard : (f U).card = U.card := by
        have : q * (f U).card = q * U.card := by linarith
        exact_mod_cast mul_left_cancel₀ hq.ne' this
      have hsubset : U ⊆ f U :=
        Finset.inter_eq_right.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          hover.ge)
      exact (Finset.eq_of_subset_of_card_le hsubset hcard.le).symm
    · rw [min_eq_right hlt.le] at hover
      rw [hover] at hval
      have : ((f U).card : ℝ) < U.card := mod_cast hlt
      nlinarith
  by_contra hne
  set L := (f ∅).card with hL
  -- Take a largest offered bundle below the maximal size, and the maximal one closest to it.
  set menu := G.powerset.image f with hmenu
  have mem_menu : ∀ T, f T ∈ menu := fun T ↦
    Finset.mem_image.2 ⟨f T, Finset.mem_powerset.2 (hsub T), self T⟩
  have self_menu : ∀ U ∈ menu, f U = U := by
    intro U hU
    obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hU
    exact self V
  have size_le : ∀ U ∈ menu, U.card ≤ L := fun U hU ↦ self_menu U hU ▸ hmax U
  obtain ⟨U, hU, hUmax⟩ := Finset.exists_max_image (menu.filter fun S ↦ S.card < L) Finset.card
    ⟨f T, Finset.mem_filter.2 ⟨mem_menu T, (hmax T).lt_of_ne hne⟩⟩
  obtain ⟨hUmenu, hUlt⟩ := Finset.mem_filter.1 hU
  obtain ⟨A, hA, hAmax⟩ := Finset.exists_max_image (menu.filter fun S ↦ S.card = L)
    (fun S ↦ (S ∩ U).card) ⟨f ∅, Finset.mem_filter.2 ⟨mem_menu ∅, rfl⟩⟩
  obtain ⟨hAmenu, hAL⟩ := Finset.mem_filter.1 hA
  have hUG : U ⊆ G := self_menu U hUmenu ▸ hsub U
  have hAG : A ⊆ G := self_menu A hAmenu ▸ hsub A
  set t := U.card with ht
  set m := (A ∩ U).card with hm
  have hUA : q * L + (p - q) * m ≤ p * t := by
    have h := hic U A
    rw [self_menu A hAmenu, self_menu U hUmenu, Finset.inter_self, hAL, ← ht, ← hm] at h
    linarith
  have hmL : m ≤ L := hAL ▸ Finset.card_le_card Finset.inter_subset_left
  have htL : (t : ℝ) + 1 ≤ L := mod_cast Nat.succ_le_of_lt hUlt
  -- The least number of goods of `A` outside `U` whose addition makes `A` preferred to `U`.
  have hex : ∃ k : ℕ, p * t < q * L + (p - q) * (m + k) := by
    refine ⟨L - m, ?_⟩
    rw [Nat.cast_sub hmL]
    nlinarith
  set k := Nat.find hex with hk
  have hkspec : p * t < q * L + (p - q) * (m + k) := Nat.find_spec hex
  have hkle : k ≤ L - m := Nat.find_le (by
    rw [Nat.cast_sub hmL]
    nlinarith)
  have hklt : k < L - m := by
    refine hkle.lt_of_ne fun heq ↦ ?_
    have hk0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero, add_zero] at hkspec
      linarith
    refine Nat.find_min hex (m := k - 1) (by omega) ?_
    have hsum : (m : ℝ) + (k - 1 : ℕ) = L - 1 := by
      have : m + (k - 1) + 1 = L := by omega
      have : (m : ℝ) + (k - 1 : ℕ) + 1 = L := mod_cast this
      linarith
    rw [hsum]
    nlinarith
  have hsdiff : (A \ U).card = L - m := by
    rw [Finset.card_sdiff, Finset.inter_comm, hAL]
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (hkle.trans_eq hsdiff.symm)
  set W := U ∪ X with hW
  have hdisj : Disjoint U X := Finset.disjoint_of_subset_right hXsub Finset.disjoint_sdiff
  have hWcard : W.card = t + k := by rw [hW, Finset.card_union_of_disjoint hdisj, hXcard]
  have hWG : W ⊆ G := Finset.union_subset hUG fun g hg ↦
    hAG (Finset.mem_sdiff.1 (hXsub hg)).1
  set C := f W with hC
  have hAW : m + k ≤ (A ∩ W).card := by
    have hsubset : (A ∩ U) ∪ X ⊆ A ∩ W := by
      refine Finset.union_subset (Finset.inter_subset_inter_left Finset.subset_union_left) ?_
      exact fun g hg ↦ Finset.mem_inter.2
        ⟨(Finset.mem_sdiff.1 (hXsub hg)).1, Finset.mem_union_right _ hg⟩
    have := Finset.card_le_card hsubset
    rwa [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_right hdisj), hXcard] at this
  have hCval : p * t < p * C.card := by
    have h := hic W A
    rw [self_menu A hAmenu, ← hC, hAL] at h
    have hAW' : (m : ℝ) + k ≤ (A ∩ W).card := mod_cast hAW
    have hCW : ((C ∩ W).card : ℝ) ≤ C.card := mod_cast Finset.card_le_card Finset.inter_subset_left
    nlinarith [mul_le_mul_of_nonneg_left hAW' ha.le, mul_le_mul_of_nonneg_left hCW ha.le]
  have htC : t < C.card := by
    have h : (t : ℝ) < C.card := lt_of_mul_lt_mul_left hCval hp.le
    exact_mod_cast h
  have hCL : C.card = L := by
    refine (size_le C (mem_menu W)).antisymm (not_lt.1 fun hlt ↦ ?_)
    exact htC.not_ge (hUmax C (Finset.mem_filter.2 ⟨mem_menu W, hlt⟩))
  have hover := hpo W
  rw [← hC, Finset.inter_eq_left.2 hWG, hWcard, hCL] at hover
  obtain hle | hgt := le_or_gt (t + k) L
  · rw [min_eq_left hle] at hover
    have hWC : W ⊆ C := Finset.inter_eq_right.1
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hWcard.le.trans hover.ge))
    have h := hic U C
    rw [self_menu C (mem_menu W), self_menu U hUmenu, Finset.inter_self, hCL,
      Finset.inter_eq_right.2 (Finset.subset_union_left.trans hWC), ← ht] at h
    nlinarith
  · rw [min_eq_right hgt.le] at hover
    have hCW : C ⊆ W := Finset.inter_eq_left.1
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hCL.le.trans hover.ge))
    have hCU : C.card ≤ (C ∩ U).card + k := by
      have hsubset : C ⊆ (C ∩ U) ∪ X := fun g hg ↦ by
        obtain h | h := Finset.mem_union.1 (hCW hg)
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hg, h⟩)
        · exact Finset.mem_union_right _ h
      exact hXcard ▸ (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
    have := hAmax C (Finset.mem_filter.2 ⟨mem_menu W, hCL⟩)
    omega

/-- Against an opponent who values no good highly, Pareto efficiency gives an agent as many of
its highly valued goods as its bundle size allows. -/
private theorem card_inter_eq_min_of_isParetoEfficient {q p : ℝ} (hqp : q < p)
    {a b : I} (hab : a ≠ b) (huniv : ∀ i, i = a ∨ i = b) (H : I → Finset Good) (ha : H a = ∅)
    (A : Alloc G I)
    (hPO : IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ A) :
    (bundle A b ∩ H b).card = min (H b ∩ G).card (bundle A b).card := by
  have hle : (bundle A b ∩ H b).card ≤ min (H b ∩ G).card (bundle A b).card := by
    refine le_min (Finset.card_le_card fun g hg ↦ ?_) (Finset.card_le_card Finset.inter_subset_left)
    rw [Finset.mem_inter] at hg ⊢
    exact ⟨hg.2, bundle_subset A b hg.1⟩
  refine hle.antisymm (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.1 hlt
  -- Exchange a high good held by the other agent with a low good held by `b`.
  obtain ⟨x, hx, hxA⟩ : ∃ x ∈ H b ∩ G, x ∉ bundle A b := by
    by_contra h
    push Not at h
    refine hlt1.not_ge (Finset.card_le_card fun g hg ↦ Finset.mem_inter.2 ⟨h g hg, ?_⟩)
    exact (Finset.mem_inter.1 hg).1
  obtain ⟨y, hy, hyH⟩ : ∃ y ∈ bundle A b, y ∉ H b := by
    by_contra h
    push Not at h
    refine hlt2.not_ge (Finset.card_le_card fun g hg ↦ Finset.mem_inter.2 ⟨hg, h g hg⟩)
  obtain ⟨hxH, hxG⟩ := Finset.mem_inter.1 hx
  obtain ⟨hyG, hyb⟩ := mem_bundle.1 hy
  have hxa : A ⟨x, hxG⟩ = a :=
    (huniv _).resolve_right fun h ↦ hxA (mem_bundle.2 ⟨hxG, h⟩)
  set B : Alloc G I := A ∘ Equiv.swap ⟨x, hxG⟩ ⟨y, hyG⟩ with hB
  have hBx : B ⟨x, hxG⟩ = b := by simp [hB, hyb]
  have hcard : ∀ i, (bundle B i).card = (bundle A i).card := card_bundle_comp_perm A _
  have hgain : (bundle A b ∩ H b).card < (bundle B b ∩ H b).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun g hg ↦ ?_) |>.2
      ⟨x, Finset.mem_inter.2 ⟨mem_bundle.2 ⟨hxG, hBx⟩, hxH⟩,
        fun h ↦ hxA (Finset.mem_inter.1 h).1⟩)
    obtain ⟨hgA, hgH⟩ := Finset.mem_inter.1 hg
    obtain ⟨hgG, hgb⟩ := mem_bundle.1 hgA
    have hgx : (⟨g, hgG⟩ : ↥G) ≠ ⟨x, hxG⟩ := fun h ↦ by
      have e : g = x := congrArg Subtype.val h
      exact hxA (e ▸ hgA)
    have hgy : (⟨g, hgG⟩ : ↥G) ≠ ⟨y, hyG⟩ := fun h ↦ by
      have e : g = y := congrArg Subtype.val h
      exact hyH (e ▸ hgH)
    refine Finset.mem_inter.2 ⟨mem_bundle.2 ⟨hgG, ?_⟩, hgH⟩
    rw [hB, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hgx hgy, hgb]
  have hp : 0 < p - q := sub_pos.2 hqp
  have hweak : ∀ i, bundleValue (bivaluedWeight q p H) i (bundle A i) ≤
      bundleValue (bivaluedWeight q p H) i (bundle B i) := by
    intro i
    rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, hcard]
    obtain rfl | rfl := huniv i
    · simp [ha]
    · gcongr
  refine ((isParetoEfficient_valuePreference_iff _ A).1 hPO B hweak b).not_gt ?_
  rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight, hcard]
  gcongr

/-- **Two-agent quota rigidity.** For two agents with bi-valued valuations, every truthful rule
that is Pareto efficient at every report profile gives each agent the same number of goods at
every profile. -/
theorem card_bundle_eq_of_isTruthfulRule [Fintype I] (hI : Fintype.card I = 2) {q p : ℝ}
    (hq : 0 < q) (hqp : q < p) {M : (I → Finset Good) → Alloc G I} (hIC : IsTruthfulRule q p M)
    (hPO : ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H))
    (H H' : I → Finset Good) (i : I) : (bundle (M H) i).card = (bundle (M H') i).card := by
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hI)
  have two : ∀ i, i = a ∨ i = b := fun i ↦ by
    have := huniv ▸ Finset.mem_univ i
    simpa using this
  set E : I → Finset Good := fun _ ↦ ∅ with hE
  have total : ∀ H, (bundle (M H) a).card + (bundle (M H) b).card = G.card := fun H ↦ by
    rw [← sum_card_bundle (M H), huniv, Finset.sum_pair hab]
  -- Facing an indifferent opponent, an agent's number of goods does not depend on its report.
  have flat : ∀ c d : I, c ≠ d → (∀ i, i = c ∨ i = d) → ∀ T,
      (bundle (M (Function.update E d T)) d).card = (bundle (M E) d).card := by
    intro c d hcd hcover T
    have hEd : Function.update E d ∅ = E := Function.update_eq_self d E
    have report : ∀ T T', Function.update (Function.update E d T) d T' = Function.update E d T' :=
      fun T T' ↦ Function.update_idem _ _ _
    rw [← congrArg (fun H ↦ (bundle (M H) d).card) hEd]
    refine card_const_of_menu hq hqp (fun T ↦ bundle (M (Function.update E d T)) d)
      (fun T ↦ bundle_subset _ _) (fun T ↦ ?_) (fun T T' ↦ ?_) (fun T ↦ ?_) T
    · have hEc : Function.update E d T c = ∅ := by rw [Function.update_of_ne hcd, hE]
      simpa only [Function.update_self] using
        card_inter_eq_min_of_isParetoEfficient hqp hcd hcover _ hEc _ (hPO _)
    · have h := (isTruthfulRule_iff q p M).1 hIC (Function.update E d T) d T'
      simpa only [report, bundleValue_bivaluedWeight, Function.update_self] using h
    · have h := hIC.card_bundle_le_report_empty hq (Function.update E d T) d
      simpa only [report] using h
  have two' : ∀ i, i = b ∨ i = a := fun i ↦ (two i).symm
  have key : ∀ H, (bundle (M H) a).card = (bundle (M E) a).card := by
    intro H
    refine le_antisymm ?_ ?_
    · have h := hIC.card_bundle_le_report_empty hq H a
      have hupd : Function.update H a ∅ = Function.update E b (H b) := by
        funext k
        obtain rfl | rfl := two k
        · rw [Function.update_self, Function.update_of_ne hab, hE]
        · rw [Function.update_of_ne hab.symm, Function.update_self]
      rw [hupd] at h
      have := flat a b hab two (H b)
      have := total (Function.update E b (H b))
      have := total E
      omega
    · have h := hIC.card_bundle_le_report_empty hq H b
      have hupd : Function.update H b ∅ = Function.update E a (H a) := by
        funext k
        obtain rfl | rfl := two k
        · rw [Function.update_of_ne hab, Function.update_self]
        · rw [Function.update_self, Function.update_of_ne hab.symm, hE]
      rw [hupd] at h
      have := flat b a hab.symm two' (H a)
      have := total (Function.update E a (H a))
      have := total E
      have := total H
      omega
  obtain rfl | rfl := two i
  · rw [key, key H']
  · have := key H
    have := key H'
    have := total H
    have := total H'
    omega

/-- **Price independence for two agents.** For rules that are Pareto efficient at every report
profile, being truthful does not depend on the two prices, as long as `0 < q < p`. -/
theorem isTruthfulRule_congr_of_isParetoEfficient [Fintype I] (hI : Fintype.card I = 2)
    {q p q' p' : ℝ} (hq : 0 < q) (hqp : q < p) (hq' : 0 < q') (hqp' : q' < p')
    {M : (I → Finset Good) → Alloc G I}
    (hPO : ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) :
    IsTruthfulRule q p M ↔ IsTruthfulRule q' p' M := by
  -- With constant quotas, truthfulness only compares numbers of highly valued goods.
  have transfer : ∀ q p q' p' : ℝ, 0 < q → q < p → q' < p' →
      (∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H)) →
      IsTruthfulRule q p M → IsTruthfulRule q' p' M := by
    intro q p q' p' hq hqp hqp' hPO hIC
    rw [isTruthfulRule_iff]
    intro H i report
    have hsize := card_bundle_eq_of_isTruthfulRule hI hq hqp hIC hPO
      (Function.update H i report) H i
    have h := (isTruthfulRule_iff q p M).1 hIC H i report
    simp only [bundleValue_bivaluedWeight, hsize] at h ⊢
    have hhigh := le_of_mul_le_mul_left (le_of_add_le_add_left h) (sub_pos.2 hqp)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hhigh (sub_nonneg.2 hqp'.le)) _
  refine ⟨transfer q p q' p' hq hqp hqp' hPO, transfer q' p' q p hq' hqp' hqp fun H ↦ ?_⟩
  exact (isParetoEfficient_bivaluedWeight_congr hq hqp hq' hqp' H (M H)).1 (hPO H)

end MathEconLib.FairDivision
