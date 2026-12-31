/-
Basic definitions: a closed oriented pseudomanifold on an ordered vertex set,
vectors in general position at its vertices, cone coordinates and the signed
cone degree.  Dimension is written `n = m + 1`.
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

open Finset

namespace DegreeBound

variable {m V : ℕ}

/-- The position of `a` relative to the ridge `R`: the number of elements of `R`
smaller than `a`.  This is the (0-based) index of `a` in the ordered set `R ∪ {a}`. -/
def pos (R : Finset (Fin V)) (a : Fin V) : ℕ := (R.filter (· < a)).card

/-- A coherently oriented closed pseudomanifold with facets of `m+1` vertices:
every facet has `m+1` vertices, every ridge of a facet lies in exactly one other
facet, and the signs `eps` form a cycle (the two terms at each ridge cancel). -/
structure Manifold (m V : ℕ) where
  facets : Finset (Finset (Fin V))
  card_facet : ∀ F ∈ facets, F.card = m + 1
  other : ∀ F ∈ facets, ∀ a ∈ F, ∃! G, G ∈ facets ∧ G ≠ F ∧ F.erase a ⊆ G
  eps : Finset (Fin V) → ℝ
  eps_unit : ∀ F ∈ facets, eps F = 1 ∨ eps F = -1
  coherent : ∀ F ∈ facets, ∀ G ∈ facets, ∀ a ∈ F, ∀ b ∈ G, F ≠ G →
    F.erase a = G.erase b →
    eps F * (-1) ^ pos (F.erase a) a + eps G * (-1) ^ pos (G.erase b) b = 0

/-- Vectors in general position: any at most `m+1` of them are linearly independent. -/
def GenPos (y : Fin V → Fin (m + 1) → ℝ) : Prop :=
  ∀ S : Finset (Fin V), S.card ≤ m + 1 →
    LinearIndependent ℝ (fun i : S => y i)

variable (y : Fin V → Fin (m + 1) → ℝ)

/-- The matrix whose columns (here: rows, the determinant is the same) are the
vectors of `F`, in increasing order of the vertices. -/
noncomputable def mat (F : Finset (Fin V)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  if h : F.card = m + 1 then Matrix.of (fun k => y (F.orderEmbOfFin h k)) else 0

open scoped Classical in
/-- `lam y F v i` is the coordinate of `v` on `y i` in the basis of the vectors of
`F`, and is `0` for `i ∉ F`. -/
noncomputable def lam (F : Finset (Fin V)) (v : Fin (m + 1) → ℝ) (i : Fin V) : ℝ :=
  if h : LinearIndependent ℝ (fun i : F => y i) ∧ F.card = m + 1 then
    if hi : i ∈ F then
      have : Nonempty F := ⟨⟨i, hi⟩⟩
      (basisOfLinearIndependentOfCardEqFinrank h.1 (by simp [h.2])).repr v ⟨i, hi⟩
    else 0
  else 0

/-- `u` is generic: none of its coordinates in any facet basis vanishes, that is,
`u` lies on no hyperplane spanned by the vectors of a ridge. -/
def Generic (M : Manifold m V) (u : Fin (m + 1) → ℝ) : Prop :=
  ∀ F ∈ M.facets, ∀ i ∈ F, lam y F u i ≠ 0

/-- The sign `chi F = eps F * sign det Y_F`. -/
noncomputable def chi (M : Manifold m V) (F : Finset (Fin V)) : ℝ :=
  M.eps F * (SignType.sign (mat y F).det : ℝ)

/-- The signed cone degree at `u`: the sum of `chi F` over the facets whose cone
contains `u`. -/
noncomputable def degree (M : Manifold m V) (u : Fin (m + 1) → ℝ) : ℝ :=
  ∑ F ∈ M.facets.filter (fun F => ∀ i ∈ F, 0 < lam y F u i), chi y M F

/-! ### Basic facts on coordinates -/

variable {y}

lemma GenPos.indep (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1) :
    LinearIndependent ℝ (fun i : F => y i) := hy F hF.le

lemma lam_of_not_mem {F : Finset (Fin V)} {v} {i : Fin V} (hi : i ∉ F) :
    lam y F v i = 0 := by
  unfold lam; split_ifs <;> rfl

lemma sum_lam' {F : Finset (Fin V)} (hli : LinearIndependent ℝ (fun i : F => y i))
    (hF : F.card = m + 1) (v : Fin (m + 1) → ℝ) : ∑ i ∈ F, lam y F v i • y i = v := by
  have hne : Nonempty F := by
    have : F.Nonempty := card_pos.1 (by omega)
    exact this.to_subtype
  have h := (basisOfLinearIndependentOfCardEqFinrank hli
    (by simp [hF])).sum_repr v
  rw [← sum_attach]
  refine Eq.trans ?_ h
  rw [← univ_eq_attach]
  refine sum_congr rfl fun i _ => ?_
  unfold lam
  rw [dif_pos ⟨hli, hF⟩, dif_pos i.2]
  simp

lemma sum_lam (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1)
    (v : Fin (m + 1) → ℝ) : ∑ i ∈ F, lam y F v i • y i = v := sum_lam' (hy.indep hF) hF v

lemma lam_unique' {F : Finset (Fin V)} (hli : LinearIndependent ℝ (fun i : F => y i))
    (hF : F.card = m + 1) {v : Fin (m + 1) → ℝ} {c : Fin V → ℝ} (hc : ∑ i ∈ F, c i • y i = v)
    {i : Fin V} (hi : i ∈ F) : lam y F v i = c i := by
  have h0 : ∑ i ∈ F, (lam y F v i - c i) • y i = 0 := by
    simp only [sub_smul, sum_sub_distrib]
    rw [sum_lam' hli hF, hc, sub_self]
  rw [← sum_attach] at h0
  have := Fintype.linearIndependent_iff.1 hli
    (fun i => lam y F v i - c i) (by simpa [univ_eq_attach] using h0) ⟨i, hi⟩
  exact sub_eq_zero.1 this

lemma lam_unique (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1)
    {v : Fin (m + 1) → ℝ} {c : Fin V → ℝ} (hc : ∑ i ∈ F, c i • y i = v)
    {i : Fin V} (hi : i ∈ F) : lam y F v i = c i := lam_unique' (hy.indep hF) hF hc hi

lemma lam_add' {F : Finset (Fin V)} (hli : LinearIndependent ℝ (fun i : F => y i))
    (hF : F.card = m + 1)
    (v w : Fin (m + 1) → ℝ) (i : Fin V) :
    lam y F (v + w) i = lam y F v i + lam y F w i := by
  by_cases hi : i ∈ F
  · refine lam_unique' hli hF (c := fun i => lam y F v i + lam y F w i) ?_ hi
    simp only [add_smul, sum_add_distrib, sum_lam' hli hF]
  · simp [lam_of_not_mem hi]

lemma lam_add (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1)
    (v w : Fin (m + 1) → ℝ) (i : Fin V) :
    lam y F (v + w) i = lam y F v i + lam y F w i := lam_add' (hy.indep hF) hF v w i

lemma lam_smul' {F : Finset (Fin V)} (hli : LinearIndependent ℝ (fun i : F => y i))
    (hF : F.card = m + 1)
    (a : ℝ) (v : Fin (m + 1) → ℝ) (i : Fin V) :
    lam y F (a • v) i = a * lam y F v i := by
  by_cases hi : i ∈ F
  · refine lam_unique' hli hF (c := fun i => a * lam y F v i) ?_ hi
    simp only [mul_smul, ← smul_sum, sum_lam' hli hF]
  · simp [lam_of_not_mem hi]

lemma lam_smul (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1)
    (a : ℝ) (v : Fin (m + 1) → ℝ) (i : Fin V) :
    lam y F (a • v) i = a * lam y F v i := lam_smul' (hy.indep hF) hF a v i

lemma det_mat_ne_zero' {F : Finset (Fin V)} (hli0 : LinearIndependent ℝ (fun i : F => y i))
    (hF : F.card = m + 1) :
    (mat y F).det ≠ 0 := by
  unfold mat
  rw [dif_pos hF]
  have hli : LinearIndependent ℝ (Matrix.of fun k => y (F.orderEmbOfFin hF k)).row := by
    have := hli0.comp
      (fun k => (⟨F.orderEmbOfFin hF k, F.orderEmbOfFin_mem hF k⟩ : F))
      (fun a b h => (F.orderEmbOfFin hF).injective (by simpa using h))
    exact this
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

lemma det_mat_ne_zero (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1) :
    (mat y F).det ≠ 0 := det_mat_ne_zero' (hy.indep hF) hF

/-! ### The determinant of a ridge and a vector -/

variable (y)

/-- `ridgeDet y R v` is `det [Y_R, v]`; it is linear in `v` and vanishes exactly on
the span of the vectors of the ridge `R`. -/
noncomputable def ridgeDet (R : Finset (Fin V)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
  if h : R.card = m then
    ((Matrix.detRowAlternating (R := ℝ) (n := Fin (m + 1))).toMultilinearMap).toLinearMap
      (Fin.snoc (fun k => y (R.orderEmbOfFin h k)) 0) (Fin.last m)
  else 0

variable {y}

lemma ridgeDet_apply {R : Finset (Fin V)} (hR : R.card = m) (v : Fin (m + 1) → ℝ) :
    ridgeDet y R v = Matrix.detRowAlternating
      (Fin.snoc (α := fun _ => Fin (m + 1) → ℝ) (fun k => y (R.orderEmbOfFin hR k)) v) := by
  unfold ridgeDet
  rw [dif_pos hR]
  show Matrix.detRowAlternating (Function.update _ (Fin.last m) v) = _
  rw [Fin.update_snoc_last]

lemma ridgeDet_of_mem {R : Finset (Fin V)} (hR : R.card = m) {i : Fin V} (hi : i ∈ R) :
    ridgeDet y R (y i) = 0 := by
  rw [ridgeDet_apply hR]
  have : i ∈ Set.range (R.orderEmbOfFin hR) := by
    rw [range_orderEmbOfFin]; exact hi
  obtain ⟨k, hk⟩ := this
  refine AlternatingMap.map_eq_zero_of_eq _ _ (i := k.castSucc) (j := Fin.last m) ?_
    (Fin.castSucc_lt_last k).ne
  simp [hk]

lemma orderEmb_insert {R : Finset (Fin V)} (hR : R.card = m) {a : Fin V} (ha : a ∉ R)
    (h : (insert a R).card = m + 1) (j : Fin (m + 1)) (hj : (j : ℕ) = pos R a) :
    ((insert a R).orderEmbOfFin h : Fin (m + 1) → Fin V)
      = Fin.insertNth (α := fun _ => Fin V) j a (R.orderEmbOfFin hR) := by
  symm
  refine orderEmbOfFin_unique h (fun k => ?_) ?_
  · rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨l, rfl⟩
    · simp
    · simp [orderEmbOfFin_mem]
  · rw [Fin.strictMono_insertNth_iff]
    -- the elements of `R` before position `pos R a` are those below `a`
    have key : ∀ l : Fin m, R.orderEmbOfFin hR l < a ↔ (l : ℕ) < pos R a := by
      intro l
      constructor
      · intro hl
        have : (univ.filter (fun k : Fin m => k ≤ l)).image (R.orderEmbOfFin hR)
            ⊆ R.filter (· < a) := by
          intro x hx
          simp only [mem_image, mem_filter, mem_univ, true_and] at hx ⊢
          obtain ⟨k, hk, rfl⟩ := hx
          exact ⟨orderEmbOfFin_mem _ _ _,
            lt_of_le_of_lt ((R.orderEmbOfFin hR).monotone hk) hl⟩
        have := card_le_card this
        rw [card_image_of_injective _ (R.orderEmbOfFin hR).injective] at this
        have e : (univ.filter (fun k : Fin m => k ≤ l)) = Iic l := by
          ext k; simp
        rw [e, Fin.card_Iic] at this
        unfold pos; omega
      · intro hl
        by_contra hc
        have : R.filter (· < a)
            ⊆ (univ.filter (fun k : Fin m => k < l)).image (R.orderEmbOfFin hR) := by
          intro x hx
          rw [mem_filter] at hx
          have : x ∈ Set.range (R.orderEmbOfFin hR) := by
            rw [range_orderEmbOfFin]; exact hx.1
          obtain ⟨k, rfl⟩ := this
          simp only [mem_image, mem_filter, mem_univ, true_and]
          refine ⟨k, ?_, rfl⟩
          exact (R.orderEmbOfFin hR).strictMono.lt_iff_lt.1
            (lt_of_lt_of_le hx.2 (not_lt.1 hc))
        have := card_le_card this
        rw [card_image_of_injective _ (R.orderEmbOfFin hR).injective] at this
        have e : (univ.filter (fun k : Fin m => k < l)) = Iio l := by
          ext k; simp
        rw [e, Fin.card_Iio] at this
        unfold pos at hl; omega
    refine ⟨(R.orderEmbOfFin hR).strictMono, fun l hl => ?_, fun l hl => ?_⟩
    · rw [key]; rw [Fin.lt_def] at hl; simp at hl; omega
    · have h1 : ¬ R.orderEmbOfFin hR l < a := by
        rw [key]; rw [Fin.le_def] at hl; simp at hl; omega
      refine lt_of_le_of_ne (not_lt.1 h1) ?_
      intro e
      exact ha (e ▸ orderEmbOfFin_mem _ _ _)

lemma pos_le {R : Finset (Fin V)} (hR : R.card = m) (a : Fin V) : pos R a ≤ m :=
  hR ▸ card_filter_le _ _

/-- Cramer's rule in the form used: `det Y_{R ∪ a} = (-1)^(j+m) det [Y_R, y_a]`. -/
lemma det_mat_insert {R : Finset (Fin V)} (hR : R.card = m) {a : Fin V} (ha : a ∉ R) :
    (mat y (insert a R)).det = (-1) ^ (pos R a + m) * ridgeDet y R (y a) := by
  have h : (insert a R).card = m + 1 := by rw [card_insert_of_notMem ha, hR]
  set j : Fin (m + 1) := ⟨pos R a, Nat.lt_succ_of_le (pos_le hR a)⟩ with hj
  set p : Fin m → Fin (m + 1) → ℝ := fun k => y (R.orderEmbOfFin hR k) with hp
  have e1 : (mat y (insert a R)).det = Matrix.detRowAlternating
      (Fin.insertNth (α := fun _ => Fin (m + 1) → ℝ) j (y a) p) := by
    unfold mat
    rw [dif_pos h]
    show Matrix.detRowAlternating (fun k => y ((insert a R).orderEmbOfFin h k)) = _
    congr 1
    funext k
    rw [orderEmb_insert hR ha h j rfl]
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨l, rfl⟩
    · simp
    · simp [hp]
  have e2 : ridgeDet y R (y a) = Matrix.detRowAlternating
      (Fin.insertNth (α := fun _ => Fin (m + 1) → ℝ) (Fin.last m) (y a) p) := by
    rw [ridgeDet_apply hR, Fin.insertNth_last']
  rw [e1, e2, AlternatingMap.map_insertNth, AlternatingMap.map_insertNth]
  simp only [Fin.val_last, hj, Units.smul_def, zsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← pow_add]
  have : pos R a + m + m = pos R a + 2 * m := by omega
  rw [this, pow_add, pow_mul]
  simp

/-- `det [Y_R, v] = lam_a(v) * det [Y_R, y_a]` for `v` expanded in the facet `R ∪ a`. -/
lemma ridgeDet_eq_lam' {R : Finset (Fin V)} (hR : R.card = m) {a : Fin V}
    (ha : a ∉ R) (hli : LinearIndependent ℝ (fun i : (insert a R : Finset (Fin V)) => y i))
    (v : Fin (m + 1) → ℝ) :
    ridgeDet y R v = lam y (insert a R) v a * ridgeDet y R (y a) := by
  have h : (insert a R).card = m + 1 := by rw [card_insert_of_notMem ha, hR]
  conv_lhs => rw [← sum_lam' hli h v]
  rw [sum_insert ha, map_add, map_smul, map_sum]
  have : ∑ i ∈ R, ridgeDet y R (lam y (insert a R) v i • y i) = 0 :=
    sum_eq_zero fun i hi => by rw [map_smul, ridgeDet_of_mem hR hi, smul_zero]
  rw [this, add_zero, smul_eq_mul]

lemma ridgeDet_eq_lam (hy : GenPos y) {R : Finset (Fin V)} (hR : R.card = m) {a : Fin V}
    (ha : a ∉ R) (v : Fin (m + 1) → ℝ) :
    ridgeDet y R v = lam y (insert a R) v a * ridgeDet y R (y a) :=
  ridgeDet_eq_lam' hR ha (hy _ (by rw [card_insert_of_notMem ha, hR])) v

lemma ridgeDet_ne_zero (hy : GenPos y) {R : Finset (Fin V)} (hR : R.card = m) {a : Fin V}
    (ha : a ∉ R) : ridgeDet y R (y a) ≠ 0 := by
  have h : (insert a R).card = m + 1 := by rw [card_insert_of_notMem ha, hR]
  have := det_mat_ne_zero hy h
  rw [det_mat_insert hR ha] at this
  exact right_ne_zero_of_mul this

/-! ### Facets and ridges -/

lemma Manifold.card_erase (M : Manifold m V) {F} (hF : F ∈ M.facets) {a} (ha : a ∈ F) :
    (F.erase a).card = m := by
  rw [card_erase_of_mem ha, M.card_facet F hF]; rfl

/-- The facet across the ridge `F \ a` has the form `(F \ a) ∪ b`. -/
lemma Manifold.other_eq (M : Manifold m V) {F G} (hF : F ∈ M.facets) (hG : G ∈ M.facets)
    {a} (ha : a ∈ F) (hsub : F.erase a ⊆ G) :
    ∃ b ∈ G, b ∉ F.erase a ∧ G = insert b (F.erase a) := by
  have h1 := M.card_erase hF ha
  have h2 := M.card_facet G hG
  have : (G \ F.erase a).card = 1 := by
    rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨b, hb⟩ := card_eq_one.1 this
  have hbm : b ∈ G \ F.erase a := hb ▸ mem_singleton_self _
  rw [mem_sdiff] at hbm
  refine ⟨b, hbm.1, hbm.2, ?_⟩
  rw [insert_eq, ← hb, sdiff_union_of_subset hsub]

end DegreeBound
