/-
The cancellation lemma, evaluated at a generic point.  Instead of treating a
rational function of `n` variables we restrict to a line `u + t b`: after
clearing denominators we get a polynomial in `t` with more roots than its
degree.
-/
import DegreeBound.Invariance
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

open Finset Polynomial

namespace DegreeBound

variable {m V : ℕ} {y : Fin V → Fin (m + 1) → ℝ}

/-- The facets containing the face `A`. -/
def Manifold.star (M : Manifold m V) (A : Finset (Fin V)) : Finset (Finset (Fin V)) :=
  M.facets.filter fun F => A ⊆ F

/-- The weight `w_F = eps F / (det Y_F * ∏_{i ∈ F \ A} lam_i^F(u))`. -/
noncomputable def weight (y : Fin V → Fin (m + 1) → ℝ) (M : Manifold m V)
    (A : Finset (Fin V)) (u : Fin (m + 1) → ℝ) (F : Finset (Fin V)) : ℝ :=
  M.eps F / ((mat y F).det * ∏ i ∈ F \ A, lam y F u i)

/-- **Cancellation lemma.**  For a face `A` and fewer than `n - |A|` coordinate
factors, `∑_{F ⊇ A} w_F(u) p(lam^F(u)) = 0`. -/
theorem cancellation (hy : GenPos y) (M : Manifold m V) {u : Fin (m + 1) → ℝ}
    (hu : Generic y M u) (A : Finset (Fin V)) (s : Multiset (Fin V))
    (hs : A.card + Multiset.card s < m + 1) :
    ∑ F ∈ M.star A, weight y M A u F * (s.map (lam y F u)).prod = 0 := by
  rcases (M.star A).eq_empty_or_nonempty with h | ⟨F₀, hF₀⟩
  · simp [h]
  have hV : m < V := by
    have := card_le_univ F₀
    rw [M.card_facet F₀ (mem_filter.1 hF₀).1, Fintype.card_fin] at this
    omega
  have gu := (generic_iff hy M u).1 hu
  set d := m + 1 - A.card with hd
  -- ridges of the facets through `A` which contain `A`
  set RF : Finset (Fin V) → Finset (Finset (Fin V)) :=
    fun F => (F \ A).image fun a => F.erase a with hRF
  set RA := (M.star A).biUnion RF with hRA
  have facet : ∀ F ∈ M.star A, F ∈ M.facets ∧ A ⊆ F := fun F hF => mem_filter.1 hF
  have sdc : ∀ F ∈ M.star A, (F \ A).card = d := by
    intro F hF
    rw [card_sdiff_of_subset (facet F hF).2, M.card_facet F (facet F hF).1]
  have inj : ∀ F : Finset (Fin V), Set.InjOn (fun a => F.erase a) ↑(F \ A) := by
    intro F a ha b _ h
    exact (erase_inj F (mem_sdiff.1 ha).1).1 h
  have cardRF : ∀ F ∈ M.star A, (RF F).card = d := by
    intro F hF
    rw [hRF, card_image_of_injOn (inj F), sdc F hF]
  have RFsub : ∀ F ∈ M.star A, RF F ⊆ RA := fun F hF =>
    subset_biUnion_of_mem RF hF
  have RAr : ∀ R ∈ RA, R ∈ M.ridges ∧ A ⊆ R := by
    intro R hR
    obtain ⟨F, hF, hR⟩ := mem_biUnion.1 hR
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hR
    rw [mem_sdiff] at ha
    refine ⟨Manifold.mem_ridges.2 ⟨F, (facet F hF).1, a, ha.1, rfl⟩, fun x hx => ?_⟩
    exact mem_erase.2 ⟨fun h => ha.2 (h ▸ hx), (facet F hF).2 hx⟩
  -- a second direction `b`
  let pairs := (RA ×ˢ RA).filter fun q => q.1 ≠ q.2
  let fam : (Finset (Fin V) ⊕ (Finset (Fin V) × Finset (Fin V))) →
      ((Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun R => ridgeDet y R)
      (fun q => ridgeDet y q.1 u • ridgeDet y q.2 - ridgeDet y q.2 u • ridgeDet y q.1)
  obtain ⟨b, hb⟩ := exists_forall_ne_zero (RA.disjSum pairs) fam (by
    rintro (R | q) h
    · exact ridgeDet_ne_zero_map hy (Manifold.card_ridge (RAr _ (inl_mem_disjSum.1 h)).1) hV
    · have h := inr_mem_disjSum.1 h
      simp only [pairs, mem_filter, mem_product] at h
      exact sep_ne_zero hy (Manifold.card_ridge (RAr _ h.1.1).1)
        (Manifold.card_ridge (RAr _ h.1.2).1) h.2 (gu _ (RAr _ h.1.2).1))
  have gb : ∀ R ∈ RA, ridgeDet y R b ≠ 0 := fun R hR =>
    hb (.inl R) (inl_mem_disjSum.2 hR)
  -- the polynomials in `t`
  set ℓ : Finset (Fin V) → ℝ[X] :=
    fun R => C (ridgeDet y R b) * X + C (ridgeDet y R u) with hℓ
  set lp : Finset (Fin V) → Fin V → ℝ[X] :=
    fun F x => C (lam y F b x) * X + C (lam y F u x) with hlp
  set c : Finset (Fin V) → ℝ :=
    fun F => M.eps F / (mat y F).det * ∏ i ∈ F \ A, ridgeDet y (F.erase i) (y i) with hc
  set N : ℝ[X] := ∑ F ∈ M.star A,
    C (c F) * (s.map (lp F)).prod * ∏ R ∈ RA \ RF F, ℓ R with hN
  have evℓ : ∀ R t, (ℓ R).eval t = ridgeDet y R (u + t • b) := by
    intro R t; simp [hℓ]; ring
  have evp : ∀ F ∈ M.star A, ∀ t, ((s.map (lp F)).prod).eval t
      = (s.map (lam y F (u + t • b))).prod := by
    intro F hF t
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    have hc := M.card_facet F (facet F hF).1
    simp [hlp, lam_add hy hc, lam_smul hy hc]; ring
  have evN : ∀ t, N.eval t = ∑ F ∈ M.star A,
      c F * (s.map (lam y F (u + t • b))).prod *
        ∏ R ∈ RA \ RF F, ridgeDet y R (u + t • b) := by
    intro t
    rw [hN, eval_finsetSum]
    refine sum_congr rfl fun F hF => ?_
    rw [eval_mul, eval_mul, eval_C, evp F hF, eval_prod]
    simp only [evℓ]
  -- degree bound
  have dRA : d ≤ RA.card := cardRF F₀ hF₀ ▸ card_le_card (RFsub F₀ hF₀)
  have sd : Multiset.card s < d := by omega
  have deg : N.natDegree < RA.card := by
    have : N.natDegree ≤ Multiset.card s + (RA.card - d) := by
      refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_multiset_prod_le _).trans ?_)
        rw [Multiset.map_map]
        refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp)
        intro x hx
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx
        exact natDegree_linear_le
      · refine (natDegree_prod_le _ _).trans ?_
        refine (sum_le_card_nsmul _ _ 1 fun R _ => natDegree_linear_le).trans ?_
        rw [card_sdiff_of_subset (RFsub F hF), cardRF F hF]
        simp
    omega
  -- the roots
  set root : Finset (Fin V) → ℝ := fun R => -ridgeDet y R u / ridgeDet y R b with hroot
  have at_root : ∀ R ∈ RA, ridgeDet y R (u + root R • b) = 0 := by
    intro R hR
    have := gb R hR
    simp [hroot]; field_simp; ring
  have off_root : ∀ R ∈ RA, ∀ R' ∈ RA, R' ≠ R → ridgeDet y R' (u + root R • b) ≠ 0 := by
    intro R hR R' hR' hne h
    have hbR := gb R hR
    have := hb (.inr (R, R')) (inr_mem_disjSum.2
      (mem_filter.2 ⟨mem_product.2 ⟨hR, hR'⟩, hne.symm⟩))
    apply this
    have h' : ridgeDet y R b * ridgeDet y R' (u + root R • b) = 0 := by rw [h, mul_zero]
    simp only [map_add, map_smul, smul_eq_mul, hroot] at h'
    simp only [fam, Sum.elim_inr, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp at h'
    linear_combination -h'
  have rootinj : Set.InjOn root ↑RA := by
    intro R hR R' hR' h
    by_contra hne
    exact off_root R hR R' hR' (Ne.symm hne) (h ▸ at_root R' hR')
  have vanish : ∀ R ∈ RA, N.eval (root R) = 0 := by
    intro R hR
    set v := u + root R • b with hv
    have hRc := Manifold.card_ridge (RAr R hR).1
    have hAR := (RAr R hR).2
    have h0 := at_root R hR
    rw [← hv] at h0
    obtain ⟨F, hF, hRmem⟩ := mem_biUnion.1 hR
    obtain ⟨a, ha, hFR⟩ := mem_image.1 hRmem
    rw [mem_sdiff] at ha
    have hFm := (facet F hF).1
    obtain ⟨G, ⟨hG, hGF, hsub⟩, huniq⟩ := M.other F hFm a ha.1
    obtain ⟨b', hbG, hb', hGb⟩ := M.other_eq hFm hG ha.1 hsub
    rw [hFR] at hb' hGb hsub
    have haR : a ∉ R := hFR ▸ notMem_erase a F
    have hFa : F = insert a R := by rw [← hFR, insert_erase ha.1]
    have hGA : G ∈ M.star A := mem_filter.2 ⟨hG, hAR.trans hsub⟩
    have hRG : G.erase b' = R := by rw [hGb, erase_insert hb']
    have hb'A : b' ∉ A := fun h => hb' (hAR h)
    have RF_F : R ∈ RF F := hRmem
    have RF_G : R ∈ RF G := mem_image.2 ⟨b', mem_sdiff.2 ⟨hbG, hb'A⟩, hRG⟩
    -- only `F` and `G` contribute
    have others : ∀ H ∈ M.star A, H ≠ F ∧ H ≠ G →
        c H * (s.map (lam y H v)).prod * ∏ R' ∈ RA \ RF H, ridgeDet y R' v = 0 := by
      intro H hH hne
      have : R ∈ RA \ RF H := by
        refine mem_sdiff.2 ⟨hR, fun h => ?_⟩
        obtain ⟨x, _, hx⟩ := mem_image.1 h
        exact hne.2 (huniq H ⟨(facet H hH).1, hne.1,
          by rw [hFR, ← hx]; exact erase_subset _ _⟩)
      rw [prod_eq_zero this h0, mul_zero]
    rw [evN, ← hv, sum_eq_add_of_mem F G hF hGA hGF.symm others]
    -- the coordinates agree on the wall
    have hFa0 : lam y F v a = 0 := by
      have := ridgeDet_eq_lam hy hRc haR v
      rw [h0, ← hFa] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (ridgeDet_ne_zero hy hRc haR)
    have hsum : ∑ i ∈ R, lam y F v i • y i = v := by
      conv_rhs => rw [← sum_lam hy (M.card_facet F hFm) v]
      rw [hFa, sum_insert haR, ← hFa, hFa0, zero_smul, zero_add]
    have agree : ∀ x, lam y G v x = lam y F v x := by
      have hGR : ∀ i ∈ R, lam y G v i = lam y F v i := by
        intro i hi
        refine lam_unique hy (M.card_facet G hG)
          (c := fun j => if j = b' then 0 else lam y F v j) ?_ (hsub hi) |>.trans ?_
        · rw [hGb, sum_insert hb', if_pos rfl, zero_smul, zero_add]
          conv_rhs => rw [← hsum]
          exact sum_congr rfl fun j hj => by rw [if_neg]; rintro rfl; exact hb' hj
        · rw [if_neg]; rintro rfl; exact hb' hi
      have hGb0 : lam y G v b' = 0 := by
        have := ridgeDet_eq_lam hy hRc hb' v
        rw [h0, ← hGb] at this
        exact (mul_eq_zero.1 this.symm).resolve_right (ridgeDet_ne_zero hy hRc hb')
      intro x
      by_cases hxR : x ∈ R
      · exact hGR x hxR
      have zF : lam y F v x = 0 := by
        by_cases h : x = a
        · rw [h, hFa0]
        · exact lam_of_not_mem (by rw [hFa, mem_insert]; tauto)
      have zG : lam y G v x = 0 := by
        by_cases h : x = b'
        · rw [h, hGb0]
        · exact lam_of_not_mem (by rw [hGb, mem_insert]; tauto)
      rw [zF, zG]
    have hpG : (s.map (lam y G v)) = s.map (lam y F v) :=
      Multiset.map_congr rfl fun x _ => agree x
    rw [hpG]
    -- remaining factors
    set Q := ∏ R' ∈ RA.erase R, ridgeDet y R' v with hQ
    set Λ := ∏ i ∈ R \ A, lam y F v i with hΛ
    have hQ0 : ∀ i ∈ R \ A, lam y F v i ≠ 0 := by
      intro i hi h
      rw [mem_sdiff] at hi
      have hiF : i ∈ F := hFa ▸ mem_insert_of_mem hi.1
      have hne : F.erase i ≠ R := fun e => notMem_erase i F (e ▸ hi.1)
      have hmem : F.erase i ∈ RA :=
        RFsub F hF (mem_image.2 ⟨i, mem_sdiff.2 ⟨hiF, hi.2⟩, rfl⟩)
      apply off_root R hR _ hmem hne
      rw [← hv, ridgeDet_eq_lam hy (M.card_erase hFm hiF) (notMem_erase i F),
        insert_erase hiF, h, zero_mul]
    have hΛ0 : Λ ≠ 0 := prod_ne_zero_iff.2 hQ0
    have term : ∀ H ∈ M.star A, ∀ x ∈ H, x ∉ A → x ∉ R → H = insert x R →
        (∀ i, lam y H v i = lam y F v i) →
        c H * ∏ R' ∈ RA \ RF H, ridgeDet y R' v
          = (M.eps H * (-1) ^ pos R x) * ((-1) ^ m * Q / Λ) := by
      intro H hH x hxH hxA hxR hHx hag
      have hHm := (facet H hH).1
      have hxe : H.erase x = R := by rw [hHx, erase_insert hxR]
      have hsplit : H \ A = insert x (R \ A) := by
        rw [hHx, insert_sdiff_of_notMem _ hxA]
      have hxRA : x ∉ R \ A := fun h => hxR (mem_sdiff.1 h).1
      set K := ∏ i ∈ R \ A, ridgeDet y (H.erase i) (y i) with hK
      set E := ∏ i ∈ R \ A, ridgeDet y (H.erase i) v with hE
      have hEK : E = Λ * K := by
        rw [hE, hK, hΛ, ← prod_mul_distrib]
        refine prod_congr rfl fun i hi => ?_
        have hiH : i ∈ H := hHx ▸ mem_insert_of_mem (mem_sdiff.1 hi).1
        rw [ridgeDet_eq_lam hy (M.card_erase hHm hiH) (notMem_erase i H),
          insert_erase hiH, hag]
      have hK0 : K ≠ 0 := prod_ne_zero_iff.2 fun i hi => by
        have hiH : i ∈ H := hHx ▸ mem_insert_of_mem (mem_sdiff.1 hi).1
        exact ridgeDet_ne_zero hy (M.card_erase hHm hiH) (notMem_erase i H)
      have himg : (RF H).erase R = (R \ A).image fun i => H.erase i := by
        rw [hRF]
        simp only [hsplit, image_insert, hxe]
        rw [erase_insert]
        intro h
        obtain ⟨i, hi, e⟩ := mem_image.1 h
        exact notMem_erase i H (e ▸ (mem_sdiff.1 hi).1)
      have hRFR : R ∈ RF H := mem_image.2 ⟨x, mem_sdiff.2 ⟨hxH, hxA⟩, hxe⟩
      have hprod : (∏ R' ∈ RA \ RF H, ridgeDet y R' v) * E = Q := by
        have h1 : ∏ R' ∈ (RF H).erase R, ridgeDet y R' v = E := by
          rw [himg, prod_image]
          intro i hi j _ h
          have hiH : i ∈ H := hHx ▸ mem_insert_of_mem (mem_sdiff.1 hi).1
          exact (erase_inj H hiH).1 h
        rw [← h1, hQ]
        have : RA \ RF H = (RA.erase R) \ ((RF H).erase R) := by
          ext z
          simp only [mem_sdiff, mem_erase]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨fun e => h2 (e ▸ hRFR), h1⟩, fun h => h2 h.2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
        rw [this]
        exact prod_sdiff (erase_subset_erase R (RFsub H hH))
      have hdet : (mat y H).det = (-1) ^ (pos R x + m) * ridgeDet y R (y x) := by
        conv_lhs => rw [hHx]
        exact det_mat_insert hRc hxR
      have hκ : ridgeDet y R (y x) ≠ 0 := ridgeDet_ne_zero hy hRc hxR
      have hcH : c H = M.eps H / (mat y H).det * (ridgeDet y R (y x) * K) := by
        rw [hc]
        show _ * ∏ i ∈ H \ A, ridgeDet y (H.erase i) (y i) = _
        rw [hsplit, prod_insert hxRA, hxe]
      have hP : (∏ R' ∈ RA \ RF H, ridgeDet y R' v) = Q / (Λ * K) := by
        rw [eq_div_iff (mul_ne_zero hΛ0 hK0), ← hEK, hprod]
      have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k)⁻¹ = (-1) ^ k := by
        intro k; rw [← inv_pow]; norm_num
      rw [hcH, hP, hdet, pow_add]
      simp only [div_eq_mul_inv, mul_inv, hsq]
      field_simp
    have tF := term F hF a ha.1 ha.2 haR hFa (fun _ => rfl)
    have tG := term G hGA b' hbG hb'A hb' hGb agree
    have hcoh := M.coherent F hFm G hG a ha.1 b' hbG hGF.symm (by rw [hFR, hRG])
    rw [hFR, hRG] at hcoh
    linear_combination (s.map (lam y F v)).prod * tF + (s.map (lam y F v)).prod * tG
      + ((s.map (lam y F v)).prod * ((-1) ^ m * Q / Λ)) * hcoh
  -- so `N = 0`
  have N0 : N = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' N (RA.image root) ?_ ?_
    · intro t ht
      obtain ⟨R, hR, rfl⟩ := mem_image.1 ht
      exact vanish R hR
    · rwa [card_image_of_injOn rootinj]
  -- evaluate at `t = 0`
  have h := evN 0
  rw [N0, eval_zero] at h
  simp only [zero_smul, add_zero] at h
  set P := ∏ R ∈ RA, ridgeDet y R u with hP
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun R hR => gu R (RAr R hR).1
  have each : ∀ F ∈ M.star A,
      c F * (s.map (lam y F u)).prod * ∏ R ∈ RA \ RF F, ridgeDet y R u
        = P * (weight y M A u F * (s.map (lam y F u)).prod) := by
    intro F hF
    have hFm := (facet F hF).1
    set K := ∏ i ∈ F \ A, ridgeDet y (F.erase i) (y i) with hK
    set Λ := ∏ i ∈ F \ A, lam y F u i with hΛ
    have hE : ∏ R ∈ RF F, ridgeDet y R u = Λ * K := by
      rw [hRF]
      simp only
      rw [prod_image (inj F), hΛ, hK, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      have hiF := (mem_sdiff.1 hi).1
      rw [ridgeDet_eq_lam hy (M.card_erase hFm hiF) (notMem_erase i F), insert_erase hiF]
    have hK0 : K ≠ 0 := prod_ne_zero_iff.2 fun i hi => by
      have hiF := (mem_sdiff.1 hi).1
      exact ridgeDet_ne_zero hy (M.card_erase hFm hiF) (notMem_erase i F)
    have hΛ0 : Λ ≠ 0 := prod_ne_zero_iff.2 fun i hi => hu F hFm i (mem_sdiff.1 hi).1
    have hsplit := prod_sdiff (f := fun R => ridgeDet y R u) (RFsub F hF)
    rw [hE, ← hP] at hsplit
    have hcF : c F = M.eps F / (mat y F).det * K := rfl
    rw [← hsplit, hcF, weight, ← hΛ]
    have := det_mat_ne_zero hy (M.card_facet F hFm)
    field_simp
  rw [sum_congr rfl each, ← mul_sum] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hP0

end DegreeBound
