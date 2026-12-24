/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.Incentives

/-!
# Two-agent quota priority rules

A priority rule for agents `a` and `b` ranks the available goods using the two reports and gives
agent `a` the `k` goods of highest priority and agent `b` the rest. Goods that only `a` reports as
highly valued come first and goods that only `b` reports come last. The remaining goods, reported
by both or by neither, are ordered by a fixed rank that may depend on the good and on which of
these two cases applies.

Every such rule is truthful and Pareto efficient for every `0 < q < p`, for any number of goods,
any quota and any rank. Truthfulness holds because reporting a good as highly valued can only move
it towards the reporting agent, without moving any other good.

With four goods and quota two, ranking commonly reported goods forwards (`2 i + 1`) and unreported
goods backwards (`8 - 2 i`) also gives envy-freeness up to one good at all such prices. This
single rule depends on neither price. It is not neutral, since it uses the labels `i` of the
goods.

## Main definitions

* `topPriority κ k`: the `k` elements of smallest key under `κ`.
* `priorityRule a b r k`: the quota priority rule with fixed rank `r`.
* `mirroredRank e`: the rank used by the envy-free rule for four goods.

## Main statements

* `isTruthfulRule_priorityRule`: every priority rule is truthful.
* `isParetoEfficient_priorityRule`: every priority rule is Pareto efficient at every profile.
* `isEF1_priorityRule_mirroredRank`: the mirrored rule is EF1 for four goods and quota two.
* `exists_universal_rule_two_four`: a single rule that is truthful, EF1 and efficient at all
  prices with `0 < q < p`.

## Tags

priority rule, strategyproofness, EF1, Pareto efficiency, bi-valued valuations
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Welfare

/-! ### The elements of highest priority -/

section TopPriority

variable {α β : Type*} [Fintype α] [LinearOrder β]

/-- The `k` elements with the smallest keys: those preceded by fewer than `k` elements. -/
def topPriority (κ : α → β) (k : ℕ) : Finset α :=
  Finset.univ.filter fun x ↦ (Finset.univ.filter fun y ↦ κ y < κ x).card < k

variable {κ κ' : α → β} {k : ℕ}

theorem mem_topPriority {x : α} :
    x ∈ topPriority κ k ↔ (Finset.univ.filter fun y ↦ κ y < κ x).card < k := by
  simp [topPriority]

theorem topPriority_of_lt {x y : α} (hx : x ∈ topPriority κ k) (h : κ y < κ x) :
    y ∈ topPriority κ k := by
  rw [mem_topPriority] at hx ⊢
  refine lt_of_le_of_lt (Finset.card_le_card fun z hz ↦ ?_) hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact hz.trans h

theorem key_lt_of_mem_of_notMem (hκ : Function.Injective κ) {x y : α} (hx : x ∈ topPriority κ k)
    (hy : y ∉ topPriority κ k) : κ x < κ y := by
  refine lt_of_le_of_ne (not_lt.1 fun h ↦ hy (topPriority_of_lt hx h)) fun h ↦ hy ?_
  exact hκ h ▸ hx

theorem card_topPriority (hκ : Function.Injective κ) :
    (topPriority κ k).card = min k (Fintype.card α) := by
  set rank : α → ℕ := fun x ↦ (Finset.univ.filter fun y ↦ κ y < κ x).card with hrank
  have mono : ∀ x y, κ x < κ y → rank x < rank y := by
    intro x y h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans h
    · simpa using h
    · simp
  have inj : Function.Injective rank := by
    intro x y h
    obtain hlt | heq | hgt := lt_trichotomy (κ x) (κ y)
    · exact absurd h (mono x y hlt).ne
    · exact hκ heq
    · exact absurd h (mono y x hgt).ne'
  have lt_card : ∀ x, rank x < Fintype.card α := fun x ↦
    Finset.card_lt_univ_of_notMem (x := x) (by simp)
  have image : Finset.univ.image rank = Finset.range (Fintype.card α) := by
    refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (lt_card x)
    · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.card_univ]
  have : (topPriority κ k).image rank = Finset.range (min k (Fintype.card α)) := by
    have hfilter : (topPriority κ k).image rank = (Finset.univ.image rank).filter (· < k) := by
      rw [Finset.filter_image]
      rfl
    rw [hfilter, image]
    ext n
    simp [and_comm]
  rw [← Finset.card_image_of_injective _ inj, this, Finset.card_range]

/-- On a set closed under higher priority, the top `k` elements take as many as they can. -/
theorem card_topPriority_inter [DecidableEq α] (hκ : Function.Injective κ) {L : Finset α}
    (hL : ∀ x ∈ L, ∀ y, κ y < κ x → y ∈ L) : (topPriority κ k ∩ L).card = min k L.card := by
  have chain : topPriority κ k ⊆ L ∨ L ⊆ topPriority κ k := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨x, hx, hxL⟩ := Finset.not_subset.1 h1
    obtain ⟨y, hyL, hy⟩ := Finset.not_subset.1 h2
    exact hxL (hL y hyL x (key_lt_of_mem_of_notMem hκ hx hy))
  have hle : L.card ≤ Fintype.card α := L.card_le_univ
  obtain h | h := chain
  · have := card_topPriority (k := k) hκ
    have := Finset.card_le_card h
    rw [Finset.inter_eq_left.2 h]
    omega
  · have := card_topPriority (k := k) hκ
    have := Finset.card_le_card h
    rw [Finset.inter_eq_right.2 h]
    omega

/-- Lowering the priority of members of `P` relative to non-members cannot put more members of
`P` among the top `k`. -/
theorem card_topPriority_inter_le [DecidableEq α] (hκ : Function.Injective κ)
    (hκ' : Function.Injective κ') {P : Finset α}
    (h : ∀ x ∈ P, ∀ y ∉ P, κ y < κ x → κ' y < κ' x) :
    (topPriority κ' k ∩ P).card ≤ (topPriority κ k ∩ P).card := by
  by_contra hlt
  have hsize : (topPriority κ' k).card = (topPriority κ k).card := by
    rw [card_topPriority hκ, card_topPriority hκ']
  obtain ⟨x, hx, hxS⟩ := Finset.not_subset.1 fun hsub : topPriority κ' k ∩ P ⊆
      topPriority κ k ∩ P ↦ hlt (Finset.card_le_card hsub)
  obtain ⟨hxS', hxP⟩ := Finset.mem_inter.1 hx
  have hxS : x ∉ topPriority κ k := fun hm ↦ hxS (Finset.mem_inter.2 ⟨hm, hxP⟩)
  obtain ⟨y, hy, hyS'⟩ := Finset.not_subset.1 fun hsub : topPriority κ k \ P ⊆
      topPriority κ' k \ P ↦ by
    have := Finset.card_le_card hsub
    have := Finset.card_sdiff_add_card_inter (topPriority κ k) P
    have := Finset.card_sdiff_add_card_inter (topPriority κ' k) P
    omega
  obtain ⟨hyS, hyP⟩ := Finset.mem_sdiff.1 hy
  have hyS' : y ∉ topPriority κ' k := fun hm ↦ hyS' (Finset.mem_sdiff.2 ⟨hm, hyP⟩)
  exact hyS' (topPriority_of_lt hxS' (h x hxP y hyP (key_lt_of_mem_of_notMem hκ hyS hxS)))

/-- If `f` increases along the priority order, the top `k` elements minimize the sum of `f` among
sets of their size. -/
theorem sum_topPriority_le (hκ : Function.Injective κ) {f : α → ℕ}
    (hf : ∀ x y, f x < f y → κ x < κ y) {T : Finset α} (hT : T.card = (topPriority κ k).card) :
    ∑ x ∈ topPriority κ k, f x ≤ ∑ x ∈ T, f x := by
  classical
  set S := topPriority κ k with hS
  rw [← Finset.sum_inter_add_sum_sdiff S T f, ← Finset.sum_inter_add_sum_sdiff T S f,
    Finset.inter_comm T S]
  refine Nat.add_le_add_left ?_ _
  have hcard : (S \ T).card = (T \ S).card := by
    have := Finset.card_sdiff_add_card_inter S T
    have := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at this
    omega
  obtain hempty | hne := (T \ S).eq_empty_or_nonempty
  · rw [hempty, Finset.card_empty, Finset.card_eq_zero] at hcard
    simp [hcard]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (T \ S) f hne
  have hle : ∀ y ∈ S \ T, f y ≤ f m := fun y hy ↦ not_lt.1 fun h ↦
    (key_lt_of_mem_of_notMem hκ (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hm).2).asymm
      (hf m y h)
  calc ∑ y ∈ S \ T, f y ≤ (S \ T).card • f m := Finset.sum_le_card_nsmul _ _ _ hle
    _ = (T \ S).card • f m := by rw [hcard]
    _ ≤ ∑ x ∈ T \ S, f x := Finset.card_nsmul_le_sum _ _ _ hmin

end TopPriority

/-! ### Priority rules -/

variable {I Good : Type*} [DecidableEq I] [DecidableEq Good] {G : Finset Good}

/-- The priority score of a good: `0` if only `a` reports it, `2` if only `b` reports it and `1`
otherwise. -/
def priorityScore (a b : I) (H : I → Finset Good) (g : ↥G) : ℕ :=
  (if (g : Good) ∈ H a then 0 else 1) + if (g : Good) ∈ H b then 1 else 0

/-- Goods are ordered by score and then by the fixed rank `r`, which may depend on whether `b`
reports the good. -/
def priorityKey (a b : I) (r : Bool × ↥G ↪ ℕ) (H : I → Finset Good) (g : ↥G) : ℕ ×ₗ ℕ :=
  toLex (priorityScore a b H g, r (decide ((g : Good) ∈ H b), g))

/-- The rule that gives agent `a` the `k` goods of highest priority and agent `b` the others. -/
def priorityRule (a b : I) (r : Bool × ↥G ↪ ℕ) (k : ℕ) :
    (I → Finset Good) → Alloc G I :=
  fun H g ↦ if g ∈ topPriority (priorityKey a b r H) k then a else b

omit [DecidableEq I] [DecidableEq Good] in
private theorem priorityRule_def (a b : I) (r : Bool × ↥G ↪ ℕ) (k : ℕ) (H : I → Finset Good)
    [DecidableEq Good] : priorityRule a b r k H =
      fun g ↦ if g ∈ topPriority (priorityKey a b r H) k then a else b :=
  rfl

omit [DecidableEq I] in
theorem priorityKey_injective (a b : I) (r : Bool × ↥G ↪ ℕ) (H : I → Finset Good) :
    Function.Injective (priorityKey a b r H) := by
  intro g h hgh
  have := congrArg (fun x ↦ (ofLex x).2) hgh
  exact (Prod.ext_iff.1 (r.injective this)).2

omit [DecidableEq I] in
private theorem priorityKey_le_priorityKey {a b : I} {r : Bool × ↥G ↪ ℕ}
    {H H' : I → Finset Good} {g : ↥G}
    (h : priorityScore a b H g < priorityScore a b H' g ∨
      priorityScore a b H g = priorityScore a b H' g ∧ ((g : Good) ∈ H b ↔ (g : Good) ∈ H' b)) :
    priorityKey a b r H g ≤ priorityKey a b r H' g := by
  rw [priorityKey, priorityKey, Prod.Lex.toLex_le_toLex]
  obtain h | ⟨h, hb⟩ := h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_of_eq (by simp only [hb])⟩

section Rule

variable {a b : I} (hab : a ≠ b) (r : Bool × ↥G ↪ ℕ) (k : ℕ) (H : I → Finset Good)

private theorem card_bundle_of_priority (hab : a ≠ b) (S : Finset ↥G) :
    (bundle (fun g ↦ if g ∈ S then a else b : Alloc G I) a).card = S.card ∧
      (bundle (fun g ↦ if g ∈ S then a else b : Alloc G I) b).card = G.card - S.card := by
  have ha : (Finset.univ.filter fun g : ↥G ↦ (if g ∈ S then a else b) = a) = S := by
    ext g
    by_cases h : g ∈ S <;> simp [h, hab.symm]
  have hb : (Finset.univ.filter fun g : ↥G ↦ (if g ∈ S then a else b) = b) = Sᶜ := by
    ext g
    by_cases h : g ∈ S <;> simp [h, hab]
  refine ⟨by rw [bundle, ha, Finset.card_map], ?_⟩
  rw [bundle, hb, Finset.card_map, Finset.card_compl, Fintype.card_coe]

private theorem highCount_of_priority (hab : a ≠ b) (S : Finset ↥G) :
    highCount H (fun g ↦ if g ∈ S then a else b : Alloc G I) a =
        (S ∩ Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H a).card ∧
      highCount H (fun g ↦ if g ∈ S then a else b : Alloc G I) b +
          (S ∩ Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b).card =
        (Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b).card := by
  have ha : (Finset.univ.filter fun g : ↥G ↦ (if g ∈ S then a else b) = a ∧ (g : Good) ∈ H a) =
      S ∩ Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H a := by
    ext g
    by_cases h : g ∈ S <;> simp [h, hab.symm]
  have hb : (Finset.univ.filter fun g : ↥G ↦ (if g ∈ S then a else b) = b ∧ (g : Good) ∈ H b) =
      (Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b) \ S := by
    ext g
    by_cases h : g ∈ S <;> simp [h, hab]
  refine ⟨by rw [highCount_eq_card_filter, ha], ?_⟩
  rw [highCount_eq_card_filter, hb, Finset.inter_comm, Finset.card_sdiff_add_card_inter]

include hab

/-- With two agents, a priority rule gives `a` exactly its quota and `b` the other goods. -/
theorem card_bundle_priorityRule :
    (bundle (priorityRule a b r k H) a).card = min k G.card ∧
      (bundle (priorityRule a b r k H) b).card = G.card - min k G.card := by
  have h := card_bundle_of_priority (G := G) hab (topPriority (priorityKey a b r H) k)
  rwa [card_topPriority (priorityKey_injective a b r H), Fintype.card_coe] at h

/-- Every two-agent quota priority rule is truthful. -/
theorem isTruthfulRule_priorityRule (cover : ∀ i, i = a ∨ i = b) {q p : ℝ} (hqp : q ≤ p) :
    IsTruthfulRule q p (priorityRule a b r k) := by
  rw [isTruthfulRule_iff]
  intro H i report
  set H' := Function.update H i report with hH'
  rw [bundleValue_bivaluedWeight, bundleValue_bivaluedWeight]
  have hsize : (bundle (priorityRule a b r k H') i).card =
      (bundle (priorityRule a b r k H) i).card := by
    obtain rfl | rfl := cover i
    · rw [(card_bundle_priorityRule hab r k H').1, (card_bundle_priorityRule hab r k H).1]
    · rw [(card_bundle_priorityRule hab r k H').2, (card_bundle_priorityRule hab r k H).2]
  have hhigh : highCount H (priorityRule a b r k H') i ≤
      highCount H (priorityRule a b r k H) i := by
    have key := priorityKey_injective (G := G) a b r
    obtain rfl | hib := cover i
    · have ha : H' i = report := by simp [hH']
      have hb : H' b = H b := Function.update_of_ne hab.symm _ _
      rw [priorityRule_def, priorityRule_def, (highCount_of_priority H hab _).1,
        (highCount_of_priority H hab _).1]
      refine card_topPriority_inter_le (key H) (key H') fun x hx y hy hlt ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hxle : priorityKey i b r H x ≤ priorityKey i b r H' x := by
        refine priorityKey_le_priorityKey ?_
        by_cases h : (x : Good) ∈ report <;> simp [priorityScore, ha, hb, hx, h]
      have hyle : priorityKey i b r H' y ≤ priorityKey i b r H y := by
        refine priorityKey_le_priorityKey ?_
        by_cases h : (y : Good) ∈ report <;> simp [priorityScore, ha, hb, hy, h]
      exact hyle.trans_lt (hlt.trans_le hxle)
    · subst i
      have hb : H' b = report := by simp [hH']
      have ha : H' a = H a := Function.update_of_ne hab _ _
      have h1 := (highCount_of_priority H hab (topPriority (priorityKey a b r H') k)).2
      have h2 := (highCount_of_priority H hab (topPriority (priorityKey a b r H) k)).2
      have hmono : (topPriority (priorityKey a b r H) k ∩
            Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b).card ≤
          (topPriority (priorityKey a b r H') k ∩
            Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b).card := by
        refine card_topPriority_inter_le (key H') (key H) fun x hx y hy hlt ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hxle : priorityKey a b r H' x ≤ priorityKey a b r H x := by
          refine priorityKey_le_priorityKey ?_
          simp only [priorityScore, ha, hb, hx, ite_true, iff_true]
          by_cases h : (x : Good) ∈ report <;> simp [h]
        have hyle : priorityKey a b r H y ≤ priorityKey a b r H' y := by
          refine priorityKey_le_priorityKey ?_
          simp only [priorityScore, ha, hb, hy, ite_false, false_iff]
          by_cases h : (y : Good) ∈ report <;> simp [h]
        exact hyle.trans_lt (hlt.trans_le hxle)
      rw [priorityRule_def, priorityRule_def]
      omega
  rw [hsize]
  have : (highCount H (priorityRule a b r k H') i : ℝ) ≤ highCount H (priorityRule a b r k H) i :=
    mod_cast hhigh
  simp only [highCount] at this
  nlinarith

/-- No allocation with the same bundle sizes gives more highly valued goods than a priority
rule. -/
theorem isHighMaximal_priorityRule [Fintype I] (cover : ∀ i, i = a ∨ i = b) :
    IsHighMaximal H (priorityRule a b r k H) := by
  intro B hB
  set S := topPriority (priorityKey a b r H) k with hS
  set T := Finset.univ.filter fun g : ↥G ↦ B g = a with hT
  have hBeq : B = fun g ↦ if g ∈ T then a else b := by
    funext g
    by_cases h : B g = a
    · simp [hT, h]
    · simp [hT, (cover (B g)).resolve_left h]
  have huniv : (Finset.univ : Finset I) = {a, b} := by
    ext i
    simpa using cover i
  have hTS : T.card = S.card := by
    have h1 := (card_bundle_of_priority hab T).1
    have h2 := (card_bundle_of_priority hab S).1
    rw [← hBeq] at h1
    exact h1.symm.trans ((hB a).trans h2)
  have score : ∀ U : Finset ↥G,
      ∑ g ∈ U, priorityScore a b H g +
          (U ∩ Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H a).card =
        U.card + (U ∩ Finset.univ.filter fun g : ↥G ↦ (g : Good) ∈ H b).card := by
    intro U
    simp only [priorityScore, Finset.inter_filter, Finset.inter_univ, Finset.card_filter,
      Finset.card_eq_sum_ones U, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split <;> split <;> rfl
  have hsum : ∑ g ∈ S, priorityScore a b H g ≤ ∑ g ∈ T, priorityScore a b H g :=
    sum_topPriority_le (priorityKey_injective a b r H)
      (fun x y h ↦ Prod.Lex.toLex_lt_toLex.2 (Or.inl h)) hTS
  have hT2 := highCount_of_priority H hab T
  rw [← hBeq] at hT2
  have hS2 := highCount_of_priority H hab S
  rw [huniv, Finset.sum_pair hab, Finset.sum_pair hab, priorityRule_def, ← hS]
  have := score S
  have := score T
  omega

/-- Every two-agent quota priority rule is Pareto efficient at every report profile. -/
theorem isParetoEfficient_priorityRule [Finite I] (cover : ∀ i, i = a ∨ i = b) {q p : ℝ}
    (hq : 0 < q) (hqp : q < p) :
    IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ
      (priorityRule a b r k H) := by
  have := Fintype.ofFinite I
  exact (isParetoEfficient_valuePreference_bivaluedWeight_iff hq hqp H _).2
    (isHighMaximal_priorityRule hab r k H cover)

end Rule

/-! ### Envy-freeness -/

/-- The fixed rank of the envy-free rule for four goods labelled by `e`: commonly reported goods
are ranked forwards and unreported goods backwards. -/
def mirroredRank (e : ↥G ≃ Fin 4) : Bool × ↥G ↪ ℕ where
  toFun x := if x.1 then 2 * (e x.2 : ℕ) + 1 else 8 - 2 * (e x.2 : ℕ)
  inj' := by
    rintro ⟨c, g⟩ ⟨d, h⟩ hgh
    have hg := (e g).2
    have hh := (e h).2
    have h' : (if c then 2 * (e g : ℕ) + 1 else 8 - 2 * (e g : ℕ)) =
        if d then 2 * (e h : ℕ) + 1 else 8 - 2 * (e h : ℕ) := hgh
    have key : c = d ∧ (e g : ℕ) = e h := by
      cases c <;> cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' <;>
        first | exact ⟨rfl, by omega⟩ | (exfalso; omega)
    rw [key.1, e.injective (Fin.ext key.2)]

/-- With four goods and quota two, the mirrored priority rule is envy-free up to one good at all
prices `0 ≤ q ≤ p`. -/
theorem isEF1_priorityRule_mirroredRank {a b : I} (hab : a ≠ b) (cover : ∀ i, i = a ∨ i = b)
    (hG : G.card = 4) (e : ↥G ≃ Fin 4) (H : I → Finset Good) {q p : ℝ} (hq : 0 ≤ q)
    (hqp : q ≤ p) :
    IsEF1 G (bivaluedWeight q p H) (priorityRule a b (mirroredRank e) 2 H) := by
  set S := topPriority (priorityKey a b (mirroredRank e) H) 2 with hS
  have hinj := priorityKey_injective a b (mirroredRank e) H
  have hScard : S.card = 2 := by
    rw [hS, card_topPriority hinj, Fintype.card_coe, hG]
    rfl
  have hSc : Sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_coe, hG, hScard]
  obtain ⟨x, y, hxy, hxySet⟩ := Finset.card_eq_two.1 hScard
  obtain ⟨z, w, hzw, hzwSet⟩ := Finset.card_eq_two.1 hSc
  have hxS : x ∈ S := by simp [hxySet]
  have hyS : y ∈ S := by simp [hxySet]
  have hzS : z ∉ S := Finset.mem_compl.1 (by simp [hzwSet])
  have hwS : w ∉ S := Finset.mem_compl.1 (by simp [hzwSet])
  have before : ∀ u ∈ S, ∀ v ∉ S,
      priorityKey a b (mirroredRank e) H u < priorityKey a b (mirroredRank e) H v :=
    fun u hu v hv ↦ key_lt_of_mem_of_notMem hinj hu hv
  -- The four goods carry four different labels.
  have label : ∀ u v : ↥G, u ≠ v → (e u : ℕ) ≠ e v := fun u v huv h ↦
    huv (e.injective (Fin.ext h))
  have hxz : x ≠ z := fun h ↦ hzS (h ▸ hxS)
  have hxw : x ≠ w := fun h ↦ hwS (h ▸ hxS)
  have hyz : y ≠ z := fun h ↦ hzS (h ▸ hyS)
  have hyw : y ≠ w := fun h ↦ hwS (h ▸ hyS)
  have distinct := And.intro (label x y hxy) (And.intro (label z w hzw)
    (And.intro (label x z hxz) (And.intro (label x w hxw)
      (And.intro (label y z hyz) (label y w hyw)))))
  have bound : ∀ u : ↥G, (e u : ℕ) < 4 := fun u ↦ (e u).2
  -- A good only `a` reports precedes every other good, and a good only `b` reports follows it.
  have common : ∀ u v : ↥G,
      priorityKey a b (mirroredRank e) H u < priorityKey a b (mirroredRank e) H v →
        ((u : Good) ∈ H b → (v : Good) ∉ H b → (v : Good) ∉ H a →
          (u : Good) ∈ H a ∧ 2 * (e u : ℕ) + 1 < 8 - 2 * (e v : ℕ)) ∧
        ((u : Good) ∉ H a → (v : Good) ∈ H a → (v : Good) ∈ H b →
          (u : Good) ∉ H b ∧ 8 - 2 * (e u : ℕ) < 2 * (e v : ℕ) + 1) := by
    intro u v h
    rw [priorityKey, priorityKey, Prod.Lex.toLex_lt_toLex] at h
    refine ⟨fun hub hvb hva ↦ ?_, fun hua hva hvb ↦ ?_⟩
    · by_cases hua : (u : Good) ∈ H a
      · simp only [priorityScore, mirroredRank, hua, hub, hva, hvb, ite_true, ite_false,
          decide_true, decide_false, Function.Embedding.coeFn_mk, Bool.false_eq_true] at h
        exact ⟨hua, by omega⟩
      · simp [priorityScore, hua, hub, hva, hvb] at h
    · by_cases hub : (u : Good) ∈ H b
      · simp [priorityScore, hua, hub, hva, hvb] at h
      · simp only [priorityScore, mirroredRank, hua, hub, hva, hvb, ite_true, ite_false,
          decide_true, decide_false, Function.Embedding.coeFn_mk, Bool.false_eq_true] at h
        exact ⟨hub, by omega⟩
  -- Agent `a` cannot report exactly the two goods it does not get.
  have envy_a : (z : Good) ∈ H a → (w : Good) ∈ H a → (x : Good) ∉ H a → (y : Good) ∉ H a →
      False := by
    intro hz hw hx hy
    have high : ∀ v : ↥G, (v : Good) ∈ H a → v ∉ S → (v : Good) ∈ H b := by
      intro v hva hvS
      by_contra hvb
      have h := before x hxS v hvS
      rw [priorityKey, priorityKey, Prod.Lex.toLex_lt_toLex] at h
      simp [priorityScore, hva, hvb, hx] at h
    have hzb := high z hz hzS
    have hwb := high w hw hwS
    have h1 := ((common x z (before x hxS z hzS)).2 hx hz hzb).2
    have h2 := ((common x w (before x hxS w hwS)).2 hx hw hwb).2
    have h3 := ((common y z (before y hyS z hzS)).2 hy hz hzb).2
    have h4 := ((common y w (before y hyS w hwS)).2 hy hw hwb).2
    have := bound x
    have := bound y
    have := bound z
    have := bound w
    omega
  -- Agent `b` cannot report exactly the two goods that `a` gets.
  have envy_b : (x : Good) ∈ H b → (y : Good) ∈ H b → (z : Good) ∉ H b → (w : Good) ∉ H b →
      False := by
    intro hx hy hz hw
    have high : ∀ v : ↥G, (v : Good) ∉ H b → v ∉ S → (v : Good) ∉ H a := by
      intro v hvb hvS hva
      have h := before x hxS v hvS
      rw [priorityKey, priorityKey, Prod.Lex.toLex_lt_toLex] at h
      simp [priorityScore, hva, hvb, hx] at h
    have hza := high z hz hzS
    have hwa := high w hw hwS
    have h1 := ((common x z (before x hxS z hzS)).1 hx hz hza).2
    have h2 := ((common x w (before x hxS w hwS)).1 hx hw hwa).2
    have h3 := ((common y z (before y hyS z hzS)).1 hy hz hza).2
    have h4 := ((common y w (before y hyS w hwS)).1 hy hw hwa).2
    have := bound x
    have := bound y
    have := bound z
    have := bound w
    omega
  have sizes := card_bundle_priorityRule hab (mirroredRank e) 2 H
  rw [hG] at sizes
  have bundle_b : bundle (priorityRule a b (mirroredRank e) 2 H) b =
      {(z : Good), (w : Good)} := by
    have : (Finset.univ.filter fun g : ↥G ↦ (if g ∈ S then a else b) = b) = {z, w} := by
      rw [← hzwSet]
      ext g
      by_cases h : g ∈ S <;> simp [h, hab]
    unfold bundle priorityRule
    rw [← hS, this]
    simp
  have bundle_a : bundle (priorityRule a b (mirroredRank e) 2 H) a =
      {(x : Good), (y : Good)} := by
    have : (Finset.univ.filter fun g : ↥G ↦ (if g ∈ S then a else b) = a) = {x, y} := by
      rw [← hxySet]
      ext g
      by_cases h : g ∈ S <;> simp [h, hab.symm]
    unfold bundle priorityRule
    rw [← hS, this]
    simp
  have count : ∀ (u v : ↥G) (s : Finset Good), u ≠ v →
      (({(u : Good), (v : Good)} : Finset Good) ∩ s).card =
        (if (u : Good) ∈ s then 1 else 0) + if (v : Good) ∈ s then 1 else 0 := by
    intro u v s huv
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter,
      Finset.sum_pair fun h ↦ huv (Subtype.ext h)]
  refine isEF1_bivaluedWeight_of_card_le hq hqp fun i j hij ↦ ?_
  obtain rfl | rfl := cover i <;> obtain rfl | rfl := cover j <;> try exact absurd rfl hij
  · refine ⟨by omega, ?_⟩
    rw [highCount, bundle_a, bundle_b, count z w _ hzw, count x y _ hxy]
    by_cases hx : (x : Good) ∈ H i <;> by_cases hy : (y : Good) ∈ H i <;>
      by_cases hz : (z : Good) ∈ H i <;> by_cases hw : (w : Good) ∈ H i <;>
      simp only [hx, hy, hz, hw, ite_true, ite_false] <;>
      first | omega | exact (envy_a hz hw hx hy).elim
  · refine ⟨by omega, ?_⟩
    rw [highCount, bundle_a, bundle_b, count x y _ hxy, count z w _ hzw]
    by_cases hx : (x : Good) ∈ H i <;> by_cases hy : (y : Good) ∈ H i <;>
      by_cases hz : (z : Good) ∈ H i <;> by_cases hw : (w : Good) ∈ H i <;>
      simp only [hx, hy, hz, hw, ite_true, ite_false] <;>
      first | omega | exact (envy_b hx hy hz hw).elim

/-- **A universal rule for two agents and four goods.** A single allocation rule, independent of
the two prices, is truthful, envy-free up to one good and Pareto efficient at every report profile
for all `0 < q < p`. -/
theorem exists_universal_rule_two_four [Fintype I] (hI : Fintype.card I = 2) (hG : G.card = 4) :
    ∃ M : (I → Finset Good) → Alloc G I, ∀ q p : ℝ, 0 < q → q < p →
      IsTruthfulRule q p M ∧ (∀ H, IsEF1 G (bivaluedWeight q p H) (M H)) ∧
        ∀ H, IsParetoEfficient (valuePreference (bivaluedWeight q p H)) Set.univ (M H) := by
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hI)
  have cover : ∀ i, i = a ∨ i = b := fun i ↦ by
    have := huniv ▸ Finset.mem_univ i
    simpa using this
  have e : ↥G ≃ Fin 4 := Finset.equivFinOfCardEq hG
  refine ⟨priorityRule a b (mirroredRank e) 2, fun q p hq hqp ↦ ⟨?_, fun H ↦ ?_, fun H ↦ ?_⟩⟩
  · exact isTruthfulRule_priorityRule hab _ _ cover hqp.le
  · exact isEF1_priorityRule_mirroredRank hab cover hG e H hq.le hqp.le
  · exact isParetoEfficient_priorityRule hab _ _ H cover hq hqp

end MathEconLib.FairDivision
