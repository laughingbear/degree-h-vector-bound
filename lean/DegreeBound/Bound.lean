/-
The diagonal form, the two triangular families, and the sum over faces:
the main inequality for any coherently oriented pseudomanifold that carries a
"restriction map" `I` compatible with an order `h` of its facets.
-/
import DegreeBound.Cancel

open Finset

namespace DegreeBound

variable {m V : ℕ} {y : Fin V → Fin (m + 1) → ℝ}

/-- The property of the polar order used in the proof (a shelling property):
`I F ⊆ F`, the order `h` separates facets, each facet is the first one containing
`I F` and the last one containing `F \ I F`. -/
structure Restriction (M : Manifold m V) where
  I : Finset (Fin V) → Finset (Fin V)
  h : Finset (Fin V) → ℝ
  sub : ∀ F ∈ M.facets, I F ⊆ F
  inj : Set.InjOn h ↑M.facets
  first : ∀ F ∈ M.facets, ∀ G ∈ M.facets, I F ⊆ G → h F ≤ h G
  last : ∀ F ∈ M.facets, ∀ G ∈ M.facets, F \ I F ⊆ G → h G ≤ h F

/-- `S_A = ∑_{F ⊇ A} chi_F ∏_{i ∈ F \ A} sign lam_i^F(u)`. -/
noncomputable def faceSum (y : Fin V → Fin (m + 1) → ℝ) (M : Manifold m V)
    (u : Fin (m + 1) → ℝ) (A : Finset (Fin V)) : ℝ :=
  ∑ F ∈ M.star A, chi y M F * ∏ i ∈ F \ A, (SignType.sign (lam y F u i) : ℝ)

/-- A triangular family of products of at most `k-1` coordinates, where
`|A| + 2k = n`, is no larger than the set of positive (or negative) weights. -/
lemma card_le_of_triangular (hy : GenPos y) (M : Manifold m V) {u : Fin (m + 1) → ℝ}
    (hu : Generic y M u) (A : Finset (Fin V)) (k : ℕ) (hk : A.card + 2 * k = m + 1)
    (T : Finset (Finset (Fin V))) (hT : T ⊆ M.star A)
    (J : Finset (Fin V) → Finset (Fin V)) (h : Finset (Fin V) → ℝ)
    (inj : Set.InjOn h ↑T) (hJ : ∀ G ∈ T, J G ⊆ G) (hJc : ∀ G ∈ T, (J G).card < k)
    (tri : ∀ G ∈ T, ∀ H ∈ T, J H ⊆ G → h H ≤ h G)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    T.card ≤ ((M.star A).filter fun F => 0 < σ * weight y M A u F).card := by
  set P := (M.star A).filter fun F => 0 < σ * weight y M A u F with hP
  set w := weight y M A u with hw
  set z : Finset (Fin V) → Finset (Fin V) → ℝ :=
    fun G F => ∏ x ∈ J G, lam y F u x with hz
  have facet : ∀ F ∈ M.star A, F ∈ M.facets ∧ A ⊆ F := fun F hF => mem_filter.1 hF
  have w0 : ∀ F ∈ M.star A, w F ≠ 0 := by
    intro F hF
    have hFm := (facet F hF).1
    refine div_ne_zero ?_ (mul_ne_zero (det_mat_ne_zero hy (M.card_facet F hFm))
      (prod_ne_zero_iff.2 fun i hi => hu F hFm i (mem_sdiff.1 hi).1))
    rcases M.eps_unit F hFm with e | e <;> rw [e] <;> norm_num
  have z_ne : ∀ G, ∀ F ∈ M.star A, (z G F ≠ 0 ↔ J G ⊆ F) := by
    intro G F hF
    simp only [hz, prod_ne_zero_iff]
    constructor
    · intro h x hx
      by_contra hxF
      exact h x hx (lam_of_not_mem hxF)
    · intro h x hx
      exact hu F (facet F hF).1 x (h hx)
  -- the space spanned by the family is totally isotropic
  have iso : ∀ G ∈ T, ∀ H ∈ T, ∑ F ∈ M.star A, w F * (z G F * z H F) = 0 := by
    intro G hG H hH
    have := cancellation hy M hu A ((J G).val + (J H).val) (by
      rw [Multiset.card_add]
      have := hJc G hG
      have := hJc H hH
      simp only [card_val]; omega)
    simpa only [Multiset.map_add, Multiset.prod_add, hz, hw, prod_eq_multiset_prod] using this
  let φ : (T → ℝ) →ₗ[ℝ] (P → ℝ) :=
    LinearMap.pi fun F => ∑ G : T, z G.1 F.1 • LinearMap.proj G
  have inj_φ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    set Z : Finset (Fin V) → ℝ := fun F => ∑ G : T, z G.1 F * c G with hZ
    have hZP : ∀ F ∈ P, Z F = 0 := by
      intro F hF
      have := congr_fun hc ⟨F, hF⟩
      simpa [φ, hZ] using this
    have BZ : ∑ F ∈ M.star A, w F * (Z F * Z F) = 0 := by
      have : ∀ F, w F * (Z F * Z F)
          = ∑ G : T, ∑ H : T, (c G * c H) * (w F * (z G.1 F * z H.1 F)) := by
        intro F
        simp only [hZ]
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun G _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun H _ => by ring
      simp only [this]
      rw [sum_comm]
      refine sum_eq_zero fun G _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun H _ => ?_
      rw [← mul_sum, iso G.1 G.2 H.1 H.2, mul_zero]
    have Z0 : ∀ F ∈ M.star A, Z F = 0 := by
      have nonpos : ∀ F ∈ M.star A, σ * (w F * (Z F * Z F)) ≤ 0 := by
        intro F hF
        by_cases hFP : F ∈ P
        · simp [hZP F hFP]
        have : σ * w F ≤ 0 := not_lt.1 fun h => hFP (mem_filter.2 ⟨hF, h⟩)
        rw [← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg this (mul_self_nonneg _)
      have zero : ∑ F ∈ M.star A, σ * (w F * (Z F * Z F)) = 0 := by
        rw [← mul_sum, BZ, mul_zero]
      intro F hF
      have := (sum_eq_zero_iff_of_nonpos nonpos).1 zero F hF
      have hσ0 : σ ≠ 0 := by rcases hσ with e | e <;> rw [e] <;> norm_num
      simpa [hσ0, w0 F hF] using this
    by_contra hne
    have : (univ.filter fun G : T => c G ≠ 0).Nonempty := by
      obtain ⟨G, hG⟩ := Function.ne_iff.1 hne
      exact ⟨G, mem_filter.2 ⟨mem_univ _, hG⟩⟩
    obtain ⟨G, hG, hmin⟩ := exists_min_image _ (fun G : T => h G.1) this
    have hcG := (mem_filter.1 hG).2
    have := Z0 G.1 (hT G.2)
    simp only [hZ] at this
    rw [sum_eq_single G] at this
    · rcases mul_eq_zero.1 this with h0 | h0
      · exact (z_ne G.1 G.1 (hT G.2)).2 (hJ _ G.2) h0
      · exact hcG h0
    · intro H _ hHG
      by_contra h0
      have hc0 : c H ≠ 0 := right_ne_zero_of_mul h0
      have hz0 : z H.1 G.1 ≠ 0 := left_ne_zero_of_mul h0
      have h1 := tri G.1 G.2 H.1 H.2 ((z_ne H.1 G.1 (hT G.2)).1 hz0)
      have h2 := hmin H (mem_filter.2 ⟨mem_univ _, hc0⟩)
      exact hHG (Subtype.ext (inj H.2 G.2 (le_antisymm h1 h2)))
    · simp
  have := LinearMap.finrank_le_finrank_of_injective inj_φ
  simpa using this

/-- **Polar lemma** (Lemma 6 of the paper). -/
theorem abs_faceSum_le (hy : GenPos y) (M : Manifold m V) (ρ : Restriction M)
    {u : Fin (m + 1) → ℝ} (hu : Generic y M u) (A : Finset (Fin V)) (k : ℕ)
    (hk : A.card + 2 * k = m + 1) :
    |faceSum y M u A| ≤ (((M.star A).filter fun F => (ρ.I F \ A).card = k).card : ℝ) := by
  set w := weight y M A u with hw
  have facet : ∀ F ∈ M.star A, F ∈ M.facets ∧ A ⊆ F := fun F hF => mem_filter.1 hF
  set P := (M.star A).filter fun F => 0 < w F with hP
  set N := (M.star A).filter fun F => ¬ 0 < w F with hN
  -- the summands of `S_A` are the signs of the weights
  have term : ∀ F ∈ M.star A, chi y M F * ∏ i ∈ F \ A, (SignType.sign (lam y F u i) : ℝ)
      = if 0 < w F then 1 else -1 := by
    intro F hF
    have hFm := (facet F hF).1
    set d := (mat y F).det with hd
    set Λ := ∏ i ∈ F \ A, lam y F u i with hΛ
    have hd0 : d ≠ 0 := det_mat_ne_zero hy (M.card_facet F hFm)
    have hΛ0 : Λ ≠ 0 := prod_ne_zero_iff.2 fun i hi => hu F hFm i (mem_sdiff.1 hi).1
    have hsp : ∏ i ∈ F \ A, (SignType.sign (lam y F u i) : ℝ) = (SignType.sign Λ : ℝ) := by
      have : ∀ S : Finset (Fin V), ∏ i ∈ S, (SignType.sign (lam y F u i) : ℝ)
          = (SignType.sign (∏ i ∈ S, lam y F u i) : ℝ) := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [prod_insert ha, prod_insert ha, sign_mul, SignType.coe_mul, ih]
      exact this _
    rw [hsp]
    have hwF : w F = M.eps F / (d * Λ) := rfl
    have he := M.eps_unit F hFm
    have key : chi y M F * (SignType.sign Λ : ℝ) = M.eps F * (SignType.sign (d * Λ) : ℝ) := by
      unfold chi; rw [← hd, sign_mul, SignType.coe_mul]; ring
    rw [key, hwF]
    have hdΛ : d * Λ ≠ 0 := mul_ne_zero hd0 hΛ0
    have inv : (d * Λ < 0 ∧ (d * Λ)⁻¹ < 0) ∨ (0 < d * Λ ∧ 0 < (d * Λ)⁻¹) := by
      rcases lt_or_gt_of_ne hdΛ with h | h
      · exact Or.inl ⟨h, inv_lt_zero.2 h⟩
      · exact Or.inr ⟨h, inv_pos.2 h⟩
    rw [div_eq_mul_inv]
    rcases inv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases he with e | e <;> rw [e]
    · rw [if_neg (by linarith), sign_neg h]; simp
    · rw [if_pos (by linarith), sign_neg h]; simp
    · rw [if_pos (by linarith), sign_pos h]; simp
    · rw [if_neg (by linarith), sign_pos h]; simp
  have hS : faceSum y M u A = (P.card : ℝ) - (N.card : ℝ) := by
    unfold faceSum
    rw [sum_congr rfl term, sum_ite]
    simp [hP, hN, sub_eq_add_neg]
  have total : P.card + N.card = (M.star A).card := card_filter_add_card_filter_not _
  set lo := (M.star A).filter fun F => (ρ.I F \ A).card < k with hlo
  set mid := (M.star A).filter fun F => (ρ.I F \ A).card = k with hmid
  set hi := (M.star A).filter fun F => k < (ρ.I F \ A).card with hhi
  have parts : lo.card + mid.card + hi.card = (M.star A).card := by
    have h1 := card_filter_add_card_filter_not (s := M.star A)
      (fun F => (ρ.I F \ A).card < k)
    have h2 := card_filter_add_card_filter_not
      (s := (M.star A).filter fun F => ¬ (ρ.I F \ A).card < k)
      (fun F => (ρ.I F \ A).card = k)
    rw [filter_filter, filter_filter] at h2
    have e1 : (M.star A).filter (fun F => ¬ (ρ.I F \ A).card < k ∧ (ρ.I F \ A).card = k)
        = mid := filter_congr fun F _ => by omega
    have e2 : (M.star A).filter (fun F => ¬ (ρ.I F \ A).card < k ∧ ¬ (ρ.I F \ A).card = k)
        = hi := filter_congr fun F _ => by omega
    rw [e1, e2] at h2
    rw [← hlo] at h1
    omega
  have Ncard : N = (M.star A).filter fun F => 0 < (-1) * w F := by
    refine filter_congr fun F hF => ?_
    have hFm := (facet F hF).1
    have : w F ≠ 0 := by
      refine div_ne_zero ?_ (mul_ne_zero (det_mat_ne_zero hy (M.card_facet F hFm))
        (prod_ne_zero_iff.2 fun i hi => hu F hFm i (mem_sdiff.1 hi).1))
      rcases M.eps_unit F hFm with e | e <;> rw [e] <;> norm_num
    rw [neg_one_mul, neg_pos, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h this, le_of_lt⟩
  have Pcard : P = (M.star A).filter fun F => 0 < (1 : ℝ) * w F := by simp [hP]
  have sdc : ∀ G ∈ M.star A, (G \ A).card = 2 * k := by
    intro G hG
    rw [card_sdiff_of_subset (facet G hG).2, M.card_facet G (facet G hG).1]; omega
  have low : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      lo.card ≤ ((M.star A).filter fun F => 0 < σ * w F).card := by
    intro σ hσ
    refine card_le_of_triangular hy M hu A k hk lo (filter_subset _ _)
      (fun G => ρ.I G \ A) ρ.h ?_ ?_ ?_ ?_ σ hσ
    · intro F hF G hG e
      exact ρ.inj (facet F (mem_filter.1 hF).1).1 (facet G (mem_filter.1 hG).1).1 e
    · intro G hG
      exact sdiff_subset.trans (ρ.sub G (facet G (mem_filter.1 hG).1).1)
    · intro G hG
      exact (mem_filter.1 hG).2
    · intro G hG H hH hsub
      have hG' := (mem_filter.1 hG).1
      have hH' := (mem_filter.1 hH).1
      refine ρ.first H (facet H hH').1 G (facet G hG').1 fun x hx => ?_
      by_cases hxA : x ∈ A
      · exact (facet G hG').2 hxA
      · exact hsub (mem_sdiff.2 ⟨hx, hxA⟩)
  have high : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      hi.card ≤ ((M.star A).filter fun F => 0 < σ * w F).card := by
    intro σ hσ
    refine card_le_of_triangular hy M hu A k hk hi (filter_subset _ _)
      (fun G => (G \ ρ.I G) \ A) (fun F => -ρ.h F) ?_ ?_ ?_ ?_ σ hσ
    · intro F hF G hG e
      exact ρ.inj (facet F (mem_filter.1 hF).1).1 (facet G (mem_filter.1 hG).1).1
        (neg_injective e)
    · intro G _
      exact sdiff_subset.trans sdiff_subset
    · intro G hG
      have hG' := mem_filter.1 hG
      have e : (G \ ρ.I G) \ A = (G \ A) \ (ρ.I G \ A) := by
        ext x; simp only [mem_sdiff]; tauto
      have s : ρ.I G \ A ⊆ G \ A :=
        sdiff_subset_sdiff (ρ.sub G (facet G hG'.1).1) Subset.rfl
      rw [e, card_sdiff_of_subset s, sdc G hG'.1]
      have := card_le_card s
      rw [sdc G hG'.1] at this
      have := hG'.2
      omega
    · intro G hG H hH hsub
      have hG' := (mem_filter.1 hG).1
      have hH' := (mem_filter.1 hH).1
      refine neg_le_neg (ρ.last H (facet H hH').1 G (facet G hG').1 fun x hx => ?_)
      by_cases hxA : x ∈ A
      · exact (facet G hG').2 hxA
      · exact hsub (mem_sdiff.2 ⟨hx, hxA⟩)
  have l1 := low 1 (Or.inl rfl)
  have l2 := low (-1) (Or.inr rfl)
  have h1 := high 1 (Or.inl rfl)
  have h2 := high (-1) (Or.inr rfl)
  rw [← Pcard] at l1 h1
  rw [← Ncard] at l2 h2
  have a : P.card ≤ N.card + mid.card := by omega
  have b : N.card ≤ P.card + mid.card := by omega
  rw [hS, abs_sub_le_iff]
  have a' : (P.card : ℝ) ≤ N.card + mid.card := by exact_mod_cast a
  have b' : (N.card : ℝ) ≤ P.card + mid.card := by exact_mod_cast b
  constructor <;> linarith

/-! ### Summing over the faces -/

/-- All faces (subsets of facets) `A` with `n - |A|` even. -/
def Manifold.evenFaces (M : Manifold m V) : Finset (Finset (Fin V)) :=
  (M.facets.biUnion powerset).filter fun A => Even (m + 1 - A.card)

lemma sum_evenFaces_star (M : Manifold m V) (f : Finset (Fin V) → Finset (Fin V) → ℝ) :
    ∑ A ∈ M.evenFaces, ∑ F ∈ M.star A, f A F
      = ∑ F ∈ M.facets, ∑ B ∈ F.powerset.filter (fun B => Even B.card), f (F \ B) F := by
  rw [sum_comm' (t' := M.facets) (s' := fun F =>
    F.powerset.filter fun A => Even (m + 1 - A.card))]
  · refine sum_congr rfl fun F hF => ?_
    have hc := M.card_facet F hF
    refine sum_nbij' (fun A => F \ A) (fun B => F \ B) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_filter, mem_powerset] at hA ⊢
      refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset hA.1, hc]; exact hA.2
    · intro B hB
      rw [mem_filter, mem_powerset] at hB ⊢
      refine ⟨sdiff_subset, ?_⟩
      have := card_le_card hB.1
      rw [card_sdiff_of_subset hB.1, hc, Nat.sub_sub_self (hc ▸ this)]
      exact hB.2
    · intro A hA
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hA).1)
    · intro B hB
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hB).1)
    · intro A hA
      show f A F = f (F \ (F \ A)) F
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hA).1)]
  · intro A F
    simp only [Manifold.evenFaces, Manifold.star, mem_filter, mem_biUnion, mem_powerset]
    constructor
    · rintro ⟨⟨_, h⟩, hF, hA⟩
      exact ⟨⟨hA, h⟩, hF⟩
    · rintro ⟨⟨hA, h⟩, hF⟩
      exact ⟨⟨⟨F, hF, hA⟩, h⟩, hF, hA⟩

lemma sum_even_prod (F : Finset (Fin V)) (s : Fin V → ℝ) :
    ∑ B ∈ F.powerset.filter (fun B => Even B.card), ∏ i ∈ B, s i
      = (∏ i ∈ F, (1 + s i) + ∏ i ∈ F, (1 - s i)) / 2 := by
  have h1 : ∏ i ∈ F, (1 + s i) = ∑ B ∈ F.powerset, ∏ i ∈ B, s i := prod_one_add _
  have h2 : ∏ i ∈ F, (1 - s i) = ∑ B ∈ F.powerset, (-1) ^ B.card * ∏ i ∈ B, s i := by
    simp only [sub_eq_add_neg]
    rw [prod_one_add]
    exact sum_congr rfl fun B _ => prod_neg _
  rw [h1, h2, ← sum_add_distrib, sum_filter, sum_div]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring

lemma prod_one_add_sign (F : Finset (Fin V)) (f : Fin V → ℝ) (hf : ∀ i ∈ F, f i ≠ 0) :
    ∏ i ∈ F, (1 + (SignType.sign (f i) : ℝ))
      = if (∀ i ∈ F, 0 < f i) then 2 ^ F.card else 0 := by
  split_ifs with h
  · rw [prod_congr rfl (g := fun _ => (2 : ℝ)), prod_const]
    intro i hi
    rw [sign_pos (h i hi), SignType.coe_one]; norm_num
  · push Not at h
    obtain ⟨i, hi, hle⟩ := h
    refine prod_eq_zero hi ?_
    rw [sign_neg (lt_of_le_of_ne hle (hf i hi)), SignType.coe_neg_one]; norm_num

/-- **Lemma 4 of the paper**: `∑_{d_A even} S_A = 2^n D`. -/
theorem sum_faceSum (hy : GenPos y) (M : Manifold m V) {u : Fin (m + 1) → ℝ}
    (hu : Generic y M u) :
    ∑ A ∈ M.evenFaces, faceSum y M u A = 2 ^ (m + 1) * degree y M u := by
  have hneg : degree y M (-u) = degree y M u :=
    degree_indep hy M (generic_neg hy hu) hu
  unfold faceSum
  rw [sum_evenFaces_star]
  have each : ∀ F ∈ M.facets,
      ∑ B ∈ F.powerset.filter (fun B => Even B.card),
        chi y M F * ∏ i ∈ F \ (F \ B), (SignType.sign (lam y F u i) : ℝ)
      = 2 ^ m * ((if (∀ i ∈ F, 0 < lam y F u i) then chi y M F else 0)
          + if (∀ i ∈ F, 0 < lam y F (-u) i) then chi y M F else 0) := by
    intro F hF
    have hc := M.card_facet F hF
    have e : ∀ B ∈ F.powerset.filter (fun B => Even B.card),
        chi y M F * ∏ i ∈ F \ (F \ B), (SignType.sign (lam y F u i) : ℝ)
          = chi y M F * ∏ i ∈ B, (SignType.sign (lam y F u i) : ℝ) := by
      intro B hB
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hB).1)]
    have nl : ∀ i, lam y F (-u) i = -lam y F u i := by
      intro i
      rw [← neg_one_smul ℝ u, lam_smul hy hc, neg_one_mul]
    have m2 : ∏ i ∈ F, (1 - (SignType.sign (lam y F u i) : ℝ))
        = ∏ i ∈ F, (1 + (SignType.sign (lam y F (-u) i) : ℝ)) := by
      refine prod_congr rfl fun i _ => ?_
      rw [nl, Left.sign_neg, SignType.coe_neg, sub_eq_add_neg]
    rw [sum_congr rfl e, ← mul_sum, sum_even_prod, m2,
      prod_one_add_sign F _ (hu F hF), prod_one_add_sign F _ (generic_neg hy hu F hF), hc]
    split_ifs <;> ring
  rw [sum_congr rfl each, ← mul_sum, sum_add_distrib, ← degree_eq_sum_ite,
    ← degree_eq_sum_ite, hneg]
  ring

/-- The number of `B ⊆ F` with `|B|` even and half of `B` in `I` is `C(|F|, |I|)`. -/
lemma card_half (F I : Finset (Fin V)) (hI : I ⊆ F) :
    ((F.powerset.filter fun B => Even B.card).filter fun B => 2 * (I ∩ B).card = B.card).card
      = F.card.choose I.card := by
  rw [← card_powersetCard, filter_filter]
  have key : ∀ B : Finset (Fin V),
      (symmDiff B I).card = I.card ↔ Even B.card ∧ 2 * (I ∩ B).card = B.card := by
    intro B
    have h1 : (symmDiff B I).card = (B \ I).card + (I \ B).card := by
      rw [symmDiff_def]
      exact card_union_of_disjoint (disjoint_sdiff_sdiff)
    have h2 := card_sdiff_add_card_inter B I
    have h3 := card_sdiff_add_card_inter I B
    rw [inter_comm B I] at h2
    constructor
    · intro h
      have : 2 * (I ∩ B).card = B.card := by omega
      exact ⟨⟨(I ∩ B).card, by omega⟩, this⟩
    · rintro ⟨_, h⟩
      omega
  have mem : ∀ B : Finset (Fin V), B ⊆ F → symmDiff B I ⊆ F := by
    intro B hB x hx
    rcases mem_symmDiff.1 hx with h | h
    · exact hB h.1
    · exact hI h.1
  refine card_nbij' (fun B => symmDiff B I) (fun X => symmDiff X I) ?_ ?_ ?_ ?_
  · intro B hB
    rw [mem_coe, mem_filter, mem_powerset] at hB
    rw [mem_coe, mem_powersetCard]
    exact ⟨mem B hB.1, (key B).2 hB.2⟩
  · intro X hX
    rw [mem_coe, mem_powersetCard] at hX
    rw [mem_coe, mem_filter, mem_powerset]
    refine ⟨mem X hX.1, (key _).1 ?_⟩
    rw [symmDiff_symmDiff_cancel_right]
    exact hX.2
  · intro B _
    exact symmDiff_symmDiff_cancel_right I B
  · intro X _
    exact symmDiff_symmDiff_cancel_right I X

/-- **The main inequality, abstract form**:
`2^n |D| ≤ ∑_F C(n, |I F|)`. -/
theorem abstract_bound (hy : GenPos y) (M : Manifold m V) (ρ : Restriction M)
    {u : Fin (m + 1) → ℝ} (hu : Generic y M u) :
    2 ^ (m + 1) * |degree y M u|
      ≤ ∑ F ∈ M.facets, ((m + 1).choose (ρ.I F).card : ℝ) := by
  set g : Finset (Fin V) → Finset (Fin V) → ℝ :=
    fun A F => if 2 * (ρ.I F \ A).card = m + 1 - A.card then 1 else 0 with hg
  have step : ∀ A ∈ M.evenFaces, |faceSum y M u A| ≤ ∑ F ∈ M.star A, g A F := by
    intro A hA
    rw [Manifold.evenFaces, mem_filter, mem_biUnion] at hA
    obtain ⟨⟨F, hF, hAF⟩, k, hk⟩ := hA
    have hAc : A.card ≤ m + 1 := M.card_facet F hF ▸ card_le_card (mem_powerset.1 hAF)
    refine (abs_faceSum_le hy M ρ hu A k (by omega)).trans_eq ?_
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun G _ => by
      simp only [hg]
      exact if_congr (by omega) rfl rfl
  have h2 : (2 : ℝ) ^ (m + 1) * |degree y M u| = |∑ A ∈ M.evenFaces, faceSum y M u A| := by
    rw [sum_faceSum hy M hu, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1))]
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans_eq ?_)
  rw [sum_evenFaces_star]
  refine sum_congr rfl fun F hF => ?_
  have hc := M.card_facet F hF
  rw [← hc, ← card_half F (ρ.I F) (ρ.sub F hF), card_filter]
  push_cast
  refine sum_congr rfl fun B hB => ?_
  have hBF := mem_powerset.1 (mem_filter.1 hB).1
  have e : ρ.I F \ (F \ B) = ρ.I F ∩ B := by
    ext x
    simp only [mem_sdiff, mem_inter]
    have := @ρ.sub F hF x
    tauto
  have e2 : m + 1 - (F \ B).card = B.card := by
    have := card_le_card hBF
    rw [card_sdiff_of_subset hBF, ← hc]; omega
  simp only [hg, e, e2]

/-- `2^n |D| ≤ f · C(n, ⌊n/2⌋)`. -/
theorem abstract_bound_card (hy : GenPos y) (M : Manifold m V) (ρ : Restriction M)
    {u : Fin (m + 1) → ℝ} (hu : Generic y M u) :
    2 ^ (m + 1) * |degree y M u|
      ≤ M.facets.card * ((m + 1).choose ((m + 1) / 2) : ℝ) := by
  refine (abstract_bound hy M ρ hu).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun F _ => ?_
  exact_mod_cast Nat.choose_le_middle _ _

end DegreeBound
