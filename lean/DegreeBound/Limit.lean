/-
The quantity `s_n = limsup_V  max |D| / max (number of facets)`, the existence of
simplicial polytopes and vectors (so that the quantity is not vacuous), and the
limit `s_n → 0`.
-/
import DegreeBound.Polytope
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Vandermonde

open Finset Matrix Filter Topology Polynomial Asymptotics
open scoped Nat

namespace DegreeBound

variable {m V : ℕ}

/-- A simplicial convex `n`-polytope (`n = m+1`) with the `V` vertices `x`,
with the origin in its interior. -/
structure IsSimplicialPolytope (x : Fin V → Fin (m + 1) → ℝ) : Prop extends
    IsSimplicial x where
  vertex : ∀ i, ∃ F ∈ facets x, i ∈ F

/-- `M(n,V)`: the largest number of facets. -/
noncomputable def maxFacets (m V : ℕ) : ℕ :=
  sSup {f | ∃ x : Fin V → Fin (m + 1) → ℝ, IsSimplicialPolytope x ∧ f = (facets x).card}

/-- The largest absolute value of the degree over all simplicial polytopes with
`V` vertices, all vectors in general position and all generic directions. -/
noncomputable def maxDegree (m V : ℕ) : ℝ :=
  sSup {d | ∃ (x y : Fin V → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ),
    IsSimplicialPolytope x ∧ GenPos y ∧ PolyGeneric x y u ∧ d = |polyDegree x y u|}

/-- `s_n` for `n = m+1`. -/
noncomputable def share (m : ℕ) : ℝ :=
  limsup (fun V => maxDegree m V / maxFacets m V) atTop

/-- `2^(-n) C(n, ⌊n/2⌋)`. -/
noncomputable def middle (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / 2 ^ n

lemma middle_nonneg (n : ℕ) : 0 ≤ middle n := by unfold middle; positivity

/-! ### Existence: the moment curve -/

lemma vandermonde_indep (T : Finset (Fin V)) (α : Fin V → ℝ)
    (h : ∀ k < T.card, ∑ i ∈ T, α i * ((i : ℕ) : ℝ) ^ k = 0) : ∀ i ∈ T, α i = 0 := by
  let e := T.equivFin
  have inj : Function.Injective (fun j : Fin T.card => (((e.symm j).1 : ℕ) : ℝ)) := by
    intro a b hab
    have h' : (((e.symm a).1 : ℕ) : ℝ) = (((e.symm b).1 : ℕ) : ℝ) := hab
    have : ((e.symm a).1 : ℕ) = (e.symm b).1 := by exact_mod_cast h'
    exact e.symm.injective (Subtype.ext (Fin.ext this))
  have pw : ∀ k : Fin T.card,
      ∑ j : Fin T.card, α (e.symm j).1 * (((e.symm j).1 : ℕ) : ℝ) ^ (k : ℕ) = 0 := by
    intro k
    rw [e.symm.sum_comp (fun i : T => α i.1 * ((i.1 : ℕ) : ℝ) ^ (k : ℕ)),
      sum_coe_sort T (fun i => α i * ((i : ℕ) : ℝ) ^ (k : ℕ))]
    exact h k k.2
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj pw
  intro i hi
  have := congr_fun this (e ⟨i, hi⟩)
  simpa using this

lemma indep_of_vandermonde {ι : Type*} [AddCommGroup ι] [Module ℝ ι] (v : Fin V → ι)
    (T : Finset (Fin V))
    (h : ∀ α : Fin V → ℝ, ∑ i ∈ T, α i • v i = 0 →
      ∀ k < T.card, ∑ i ∈ T, α i * ((i : ℕ) : ℝ) ^ k = 0) :
    LinearIndependent ℝ (fun i : T => v i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set α : Fin V → ℝ := fun j => if hj : j ∈ T then g ⟨j, hj⟩ else 0 with hα
  have e : ∀ j : T, α j.1 = g j := fun j => by simp [hα]
  have : ∑ i ∈ T, α i • v i = 0 := by
    rw [← sum_coe_sort]; simpa only [e] using hg
  rw [← e]
  exact vandermonde_indep T α (h α this) i.1 i.2

/-- Vectors in general position exist. -/
lemma exists_genPos (m V : ℕ) : ∃ y : Fin V → Fin (m + 1) → ℝ, GenPos y := by
  refine ⟨fun i r => ((i : ℕ) : ℝ) ^ (r : ℕ), fun S hS => ?_⟩
  refine indep_of_vandermonde (fun (i : Fin V) (r : Fin (m + 1)) => ((i : ℕ) : ℝ) ^ (r : ℕ)) S
    fun α hα k hk => ?_
  have := congr_fun hα ⟨k, lt_of_lt_of_le hk hS⟩
  simpa using this

lemma poly_zero (z : Fin (m + 1) → ℝ) (c : ℝ) (T : Finset (Fin V)) (hT : m + 1 < T.card)
    (h : ∀ i ∈ T, ∑ r : Fin (m + 1), z r * ((i : ℕ) : ℝ) ^ ((r : ℕ) + 1) = c) :
    z = 0 ∧ c = 0 := by
  set p : ℝ[X] := (∑ r : Fin (m + 1), C (z r) * X ^ ((r : ℕ) + 1)) - C c with hp
  have p0 : p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p
      (T.image fun i : Fin V => ((i : ℕ) : ℝ)) ?_ ?_
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
      rw [hp, eval_sub, eval_finsetSum, eval_C, sub_eq_zero]
      simpa using h i hi
    · rw [card_image_of_injective]
      · refine lt_of_le_of_lt ?_ hT
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · intro a b hab
        have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := hab
        have : (a : ℕ) = b := by exact_mod_cast h'
        exact Fin.ext this
  have coeff : ∀ k, p.coeff k
      = (∑ r : Fin (m + 1), if k = (r : ℕ) + 1 then z r else 0) - if k = 0 then c else 0 := by
    intro k
    rw [hp, coeff_sub, finsetSum_coeff, coeff_C]
    simp only [coeff_C_mul_X_pow]
  constructor
  · funext r
    have := coeff ((r : ℕ) + 1)
    rw [p0, coeff_zero, if_neg (Nat.succ_ne_zero _), sub_zero, sum_eq_single r] at this
    · rw [if_pos rfl] at this; exact this.symm
    · intro s _ hsr
      rw [if_neg]
      intro e
      exact hsr (Fin.ext (by omega))
    · simp
  · have := coeff 0
    rw [p0, coeff_zero, if_pos rfl, sum_eq_zero (fun r _ => if_neg (by omega)), zero_sub] at this
    exact neg_eq_zero.1 this.symm

/-- There is a simplicial polytope with `V` vertices for every `V ≥ n+1` (`n ≥ 2`):
the cyclic polytope. -/
lemma exists_simplicialPolytope (hm : 1 ≤ m) (hV : m + 2 ≤ V) :
    ∃ x : Fin V → Fin (m + 1) → ℝ, IsSimplicialPolytope x := by
  set x0 : Fin V → Fin (m + 1) → ℝ := fun i r => ((i : ℕ) : ℝ) ^ ((r : ℕ) + 1) with hx0
  set cen : Fin (m + 1) → ℝ := (V : ℝ)⁻¹ • ∑ i, x0 i with hcen
  set x : Fin V → Fin (m + 1) → ℝ := fun i => x0 i - cen with hx
  have hV0 : (V : ℝ) ≠ 0 := by
    have : V ≠ 0 := by omega
    exact_mod_cast this
  have sumx : ∑ i, x i = 0 := by
    simp only [hx, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
    rw [hcen, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hV0, sub_self]
  have dotx0 : ∀ z : Fin (m + 1) → ℝ, ∀ i,
      z ⬝ᵥ x0 i = ∑ r : Fin (m + 1), z r * ((i : ℕ) : ℝ) ^ ((r : ℕ) + 1) := fun z i => rfl
  have dotx : ∀ z : Fin (m + 1) → ℝ, ∀ i, z ⬝ᵥ x i = z ⬝ᵥ x0 i - z ⬝ᵥ cen :=
    fun z i => dotProduct_sub _ _ _
  -- the origin is interior
  let A : (Fin V → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) := Fintype.linearCombination ℝ x
  have Aapp : ∀ w, A w = ∑ i, w i • x i := fun w => Fintype.linearCombination_apply ℝ x w
  have surj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    set z : Fin (m + 1) → ℝ := fun r => f (Pi.single r 1) with hz
    have fz : ∀ v, f v = z ⬝ᵥ v := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum, dotProduct]
      exact sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have fx : ∀ i, z ⬝ᵥ x i = 0 := by
      intro i
      rw [← fz]
      refine hf ⟨Pi.single i 1, ?_⟩
      rw [Aapp]
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have := (poly_zero z (z ⬝ᵥ cen) (univ : Finset (Fin V)) (by rw [card_univ, Fintype.card_fin]; omega) (fun i _ => by
      rw [← dotx0]
      have := fx i
      rw [dotx, sub_eq_zero] at this
      exact this)).1
    apply hf0
    refine LinearMap.ext fun v => ?_
    rw [fz, this, zero_dotProduct, LinearMap.zero_apply]
  have origin : (0 : Fin (m + 1) → ℝ) ∈ interior (convexHull ℝ (Set.range x)) := by
    rw [mem_interior_iff_mem_nhds]
    set U : Set (Fin V → ℝ) := Metric.ball 0 (1 / (2 * V * (V + 1))) with hU
    have hUn : U ∈ 𝓝 (0 : Fin V → ℝ) := Metric.ball_mem_nhds _ (by
      have : (0 : ℝ) < V := lt_of_le_of_ne (Nat.cast_nonneg _) hV0.symm
      positivity)
    have hopen := A.isOpenMap_of_finiteDimensional surj
    have := hopen.image_mem_nhds hUn
    rw [map_zero] at this
    refine mem_of_superset this ?_
    rintro _ ⟨w, hw, rfl⟩
    have Vpos : (0 : ℝ) < V := lt_of_le_of_ne (Nat.cast_nonneg _) hV0.symm
    set c : ℝ := (1 - ∑ i, w i) / V with hc
    have small : ∀ i, |w i| ≤ 1 / (2 * V * (V + 1)) := by
      intro i
      rw [hU, mem_ball_zero_iff] at hw
      exact (norm_le_pi_norm w i).trans hw.le
    have sw : |∑ i, w i| ≤ V * (1 / (2 * V * (V + 1))) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => small i).trans_eq ?_)
      simp
    have pos : ∀ i, 0 ≤ w i + c := by
      intro i
      have h1 := (abs_le.1 (small i)).1
      have h2 := (abs_le.1 sw).2
      have key : (V : ℝ) * (1 / (2 * V * (V + 1))) + V * (1 / (2 * V * (V + 1))) ≤ 1 := by
        rw [← two_mul]
        have : (2 : ℝ) * (V * (1 / (2 * V * (V + 1)))) = 1 / (V + 1) := by
          field_simp
        rw [this, div_le_one (by positivity)]
        linarith
      have : (1 / (2 * V * (V + 1) : ℝ)) ≤ c := by
        rw [hc, le_div_iff₀ Vpos]
        linarith [mul_comm (V : ℝ) (1 / (2 * V * (V + 1)))]
      linarith
    have one : ∑ i, (w i + c) = 1 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      field_simp
      ring
    have eq : A w = ∑ i, (w i + c) • x i := by
      rw [Aapp]
      simp only [add_smul, sum_add_distrib, ← smul_sum, sumx, smul_zero, add_zero]
    rw [eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => pos i) one
      fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)
  -- every supporting hyperplane meets an independent set
  have simp' : IsSimplicial x := by
    refine ⟨origin, fun z _ => ?_⟩
    set T := tight x z with hT
    have onT : ∀ i ∈ T, z ⬝ᵥ x0 i = 1 + z ⬝ᵥ cen := by
      intro i hi
      have := mem_tight.1 hi
      rw [dotx] at this; linarith
    have Tc : T.card ≤ m + 1 := by
      by_contra h
      have := poly_zero z (1 + z ⬝ᵥ cen) T (by omega) (fun i hi => by
        rw [← dotx0]; exact onT i hi)
      rw [this.1, zero_dotProduct] at this
      simp at this
    have li : LinearIndependent ℝ (fun i : T => x i) := by
      refine indep_of_vandermonde x T fun α hα k hk => ?_
      have s0 : ∑ i ∈ T, α i = 0 := by
        have := congr_arg (fun v => z ⬝ᵥ v) hα
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
        rw [← this]
        exact sum_congr rfl fun i hi => by rw [mem_tight.1 hi, mul_one]
      cases k with
      | zero => simpa using s0
      | succ k =>
        have : ∑ i ∈ T, α i • x0 i = 0 := by
          have h := hα
          simp only [hx, smul_sub, sum_sub_distrib, ← sum_smul, s0, zero_smul, sub_zero] at h
          exact h
        have := congr_fun this (⟨k, by omega⟩ : Fin (m + 1))
        simpa [hx0] using this
    let f : {i // z ⬝ᵥ x i = 1} → {i // i ∈ T} := fun i => ⟨i.1, mem_tight.2 i.2⟩
    have hf : Function.Injective f := fun a b h =>
      Subtype.ext (congrArg (fun s : {i // i ∈ T} => s.1) h)
    exact li.comp f hf
  refine ⟨x, simp', fun i => ?_⟩
  -- every point is a vertex: the parabola through `i` gives a supporting hyperplane
  set t : ℝ := ((i : ℕ) : ℝ) with ht
  set w : Fin (m + 1) → ℝ :=
    Pi.single (⟨0, by omega⟩ : Fin (m + 1)) (2 * t) - Pi.single ⟨1, by omega⟩ 1 with hw
  have wx0 : ∀ j : Fin V, w ⬝ᵥ x0 j = 2 * t * ((j : ℕ) : ℝ) - ((j : ℕ) : ℝ) ^ 2 := by
    intro j
    rw [hw, sub_dotProduct, single_dotProduct, single_dotProduct]
    simp [hx0]
  set K : ℝ := t ^ 2 - w ⬝ᵥ cen with hK
  have wx : ∀ j : Fin V, w ⬝ᵥ x j = K - (((j : ℕ) : ℝ) - t) ^ 2 := by
    intro j; rw [dotx, wx0, hK]; ring
  have Kpos : 0 < K := by
    have h0 : ∑ j, w ⬝ᵥ x j = 0 := by
      rw [← dotProduct_sum, sumx, dotProduct_zero]
    simp only [wx, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h0
    have : 0 < ∑ j : Fin V, (((j : ℕ) : ℝ) - t) ^ 2 := by
      have : ∃ j : Fin V, j ≠ i := by
        have : Nontrivial (Fin V) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne i
      obtain ⟨j, hj⟩ := this
      refine sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, ?_⟩
      have : ((j : ℕ) : ℝ) - t ≠ 0 := by
        rw [sub_ne_zero, ht]
        intro e
        exact hj (Fin.ext (by exact_mod_cast e))
      positivity
    have Vpos : (0 : ℝ) < V := lt_of_le_of_ne (Nat.cast_nonneg _) hV0.symm
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos Vpos.le (not_lt.1 h)
    linarith
  set z := K⁻¹ • w with hz
  have zx : ∀ j, z ⬝ᵥ x j = 1 - (((j : ℕ) : ℝ) - t) ^ 2 / K := by
    intro j
    rw [hz, smul_dotProduct, wx, smul_eq_mul]
    field_simp
  have zp : InPolar x z := by
    intro j
    rw [zx]
    have : 0 ≤ (((j : ℕ) : ℝ) - t) ^ 2 / K := div_nonneg (sq_nonneg _) Kpos.le
    linarith
  have zi : i ∈ tight x z := by
    rw [mem_tight, zx, ← ht, sub_self]; simp
  obtain ⟨F, hF, hsub⟩ := exists_facet_ge simp' zp
  exact ⟨F, hF, hsub zi⟩

/-! ### The bound for `s_n` -/

lemma bddAbove_facets (m V : ℕ) : BddAbove
    {f | ∃ x : Fin V → Fin (m + 1) → ℝ, IsSimplicialPolytope x ∧ f = (facets x).card} := by
  refine ⟨Fintype.card (Finset (Fin V)), ?_⟩
  rintro f ⟨x, _, rfl⟩
  exact card_le_univ _

lemma card_le_maxFacets {x : Fin V → Fin (m + 1) → ℝ} (hx : IsSimplicialPolytope x) :
    (facets x).card ≤ maxFacets m V :=
  le_csSup (bddAbove_facets m V) ⟨x, hx, rfl⟩

/-- `M(n,V) > 0` for `V ≥ n+1`: the quotient in `s_n` is a genuine one. -/
lemma maxFacets_pos (hm : 1 ≤ m) (hV : m + 2 ≤ V) : 0 < maxFacets m V := by
  obtain ⟨x, hx⟩ := exists_simplicialPolytope hm hV
  exact lt_of_lt_of_le (card_pos.2 (facets_nonempty hx.toIsSimplicial)) (card_le_maxFacets hx)

lemma abs_polyDegree_le {x y : Fin V → Fin (m + 1) → ℝ} {u} (hx : IsSimplicialPolytope x)
    (hy : GenPos y) (hu : PolyGeneric x y u) :
    |polyDegree x y u| ≤ middle (m + 1) * maxFacets m V := by
  have h := degree_le_facets hx.toIsSimplicial hy hu
  have hf : ((facets x).card : ℝ) ≤ maxFacets m V := by exact_mod_cast card_le_maxFacets hx
  rw [middle, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

lemma bddAbove_degrees (m V : ℕ) : BddAbove
    {d | ∃ (x y : Fin V → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ),
      IsSimplicialPolytope x ∧ GenPos y ∧ PolyGeneric x y u ∧ d = |polyDegree x y u|} := by
  refine ⟨middle (m + 1) * maxFacets m V, ?_⟩
  rintro d ⟨x, y, u, hx, hy, hu, rfl⟩
  exact abs_polyDegree_le hx hy hu

/-- Every degree really is bounded by `maxDegree`. -/
lemma abs_polyDegree_le_maxDegree {x y : Fin V → Fin (m + 1) → ℝ} {u}
    (hx : IsSimplicialPolytope x) (hy : GenPos y) (hu : PolyGeneric x y u) :
    |polyDegree x y u| ≤ maxDegree m V :=
  le_csSup (bddAbove_degrees m V) ⟨x, y, u, hx, hy, hu, rfl⟩

lemma maxDegree_le (m V : ℕ) : maxDegree m V ≤ middle (m + 1) * maxFacets m V := by
  refine Real.sSup_le ?_ (mul_nonneg (middle_nonneg _) (Nat.cast_nonneg _))
  rintro d ⟨x, y, u, hx, hy, hu, rfl⟩
  exact abs_polyDegree_le hx hy hu

lemma ratio_nonneg (m V : ℕ) : 0 ≤ maxDegree m V / maxFacets m V := by
  refine div_nonneg (Real.sSup_nonneg fun d hd => ?_) (Nat.cast_nonneg _)
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hd
  exact abs_nonneg _

lemma ratio_le (m V : ℕ) : maxDegree m V / maxFacets m V ≤ middle (m + 1) :=
  div_le_of_le_mul₀ (Nat.cast_nonneg _) (middle_nonneg _) (maxDegree_le m V)

/-- `0 ≤ s_n ≤ 2^(-n) C(n, ⌊n/2⌋)`. -/
theorem share_bounds (m : ℕ) : 0 ≤ share m ∧ share m ≤ middle (m + 1) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (fun V => maxDegree m V / maxFacets m V) :=
    isBoundedUnder_of_eventually_le (a := middle (m + 1))
      (Eventually.of_forall (ratio_le m))
  have hb' : IsBoundedUnder (· ≥ ·) atTop
      (fun V => maxDegree m V / maxFacets m V) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall (ratio_nonneg m))
  constructor
  · exact le_limsup_of_frequently_le
      (Eventually.of_forall (ratio_nonneg m)).frequently hb
  · exact limsup_le_of_le hb'.isCoboundedUnder_le (Eventually.of_forall (ratio_le m))

/-! ### Stirling -/

lemma centralBinom_equivalent :
    (fun k : ℕ => (k.centralBinom : ℝ) / 4 ^ k) ~[atTop]
      fun k : ℕ => 1 / Real.sqrt (Real.pi * k) := by
  have s := Stirling.factorial_isEquivalent_stirling
  have two : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  have s2 := s.comp_tendsto two
  have h := (s2.div (s.mul s)).div
    (IsEquivalent.refl (u := fun k : ℕ => (4 : ℝ) ^ k) (l := atTop))
  refine (h.congr_left (Eventually.of_forall fun k => ?_)).congr_right ?_
  · have e : (k.centralBinom : ℝ) = ((2 * k)! : ℝ) / ((k ! : ℝ) * (k ! : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose, mul_assoc] at h
      exact_mod_cast h
    simp [e]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
    push_cast
    have e1 : Real.sqrt (2 * (2 * (k : ℝ)) * Real.pi) = 2 * Real.sqrt (Real.pi * k) := by
      rw [show 2 * (2 * (k : ℝ)) * Real.pi = 2 ^ 2 * (Real.pi * k) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have e2 : Real.sqrt (2 * (k : ℝ) * Real.pi) * Real.sqrt (2 * (k : ℝ) * Real.pi)
        = 2 * (Real.sqrt (Real.pi * k) * Real.sqrt (Real.pi * k)) := by
      rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]; ring
    have e3 : (2 * (k : ℝ) / Real.exp 1) ^ (2 * k)
        = 4 ^ k * (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k) := by
      rw [mul_div_assoc, mul_pow, pow_mul, ← pow_add, two_mul k]
      norm_num
    have hs : Real.sqrt (Real.pi * k) ≠ 0 := by
      have := Real.pi_pos
      positivity
    have hp : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [e1, e3, mul_mul_mul_comm (Real.sqrt (2 * (k : ℝ) * Real.pi)), e2]
    field_simp

lemma middle_even (k : ℕ) : middle (2 * k) = (k.centralBinom : ℝ) / 4 ^ k := by
  rw [middle, Nat.centralBinom_eq_two_mul_choose, show 2 * k / 2 = k by omega, pow_mul]
  norm_num

lemma middle_odd (k : ℕ) : middle (2 * k + 1) = ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) := by
  have h : (k + 1).centralBinom = 2 * (2 * k + 1).choose k := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.choose_succ_succ, Nat.succ_eq_add_one, ← Nat.choose_symm_half k]
    ring
  rw [middle, show (2 * k + 1) / 2 = k by omega, h, pow_succ, pow_succ, pow_mul]
  push_cast
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  field_simp

/-- `2^(-n) C(n, ⌊n/2⌋) ~ sqrt (2 / (π n))`. -/
theorem middle_equivalent :
    middle ~[atTop] fun n : ℕ => Real.sqrt (2 / (Real.pi * n)) := by
  set g : ℕ → ℝ := fun n => Real.sqrt (2 / (Real.pi * n)) with hg
  have g0 : ∀ᶠ n in atTop, g n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := Real.pi_pos
    positivity
  rw [isEquivalent_iff_tendsto_one g0]
  have c : Tendsto (fun k : ℕ => (k.centralBinom : ℝ) / 4 ^ k * Real.sqrt (Real.pi * k))
      atTop (𝓝 1) := by
    have z : ∀ᶠ k : ℕ in atTop, 1 / Real.sqrt (Real.pi * k) ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have : (0 : ℝ) < k := by exact_mod_cast hk
      have := Real.pi_pos
      positivity
    have := (isEquivalent_iff_tendsto_one z).1 centralBinom_equivalent
    refine this.congr fun k => ?_
    simp [div_eq_mul_inv]
  have half : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  -- even `n`
  have even : Tendsto (fun k : ℕ => middle (2 * k) / g (2 * k)) atTop (𝓝 1) := by
    refine c.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have : g (2 * k) = (Real.sqrt (Real.pi * k))⁻¹ := by
      rw [hg, ← Real.sqrt_inv]
      push_cast
      field_simp
    rw [middle_even, this, div_inv_eq_mul]
  -- odd `n`
  have odd : Tendsto (fun k : ℕ => middle (2 * k + 1) / g (2 * k + 1)) atTop (𝓝 1) := by
    have c1 := c.comp (tendsto_add_atTop_nat 1)
    have r : Tendsto (fun k : ℕ => Real.sqrt (1 - (1 / 2) * (1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
      have := (this.const_sub 1).sqrt
      simpa using this
    have := c1.mul r
    rw [mul_one] at this
    refine this.congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have e : Real.sqrt (Real.pi * ((k : ℝ) + 1)) * Real.sqrt (1 - 1 / 2 * (1 / ((k : ℝ) + 1)))
        = (g (2 * k + 1))⁻¹ := by
      have := Real.pi_pos
      rw [← Real.sqrt_mul (by positivity), hg, ← Real.sqrt_inv]
      congr 1
      push_cast
      field_simp
      ring
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [middle_odd, mul_assoc, e, div_eq_mul_inv (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1))]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, h1⟩ := Metric.tendsto_atTop.1 even ε hε
  obtain ⟨N2, h2⟩ := Metric.tendsto_atTop.1 odd ε hε
  refine ⟨2 * max N1 N2 + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact h1 k (by omega)
  · exact h2 k (by omega)

lemma middle_tendsto_zero : Tendsto middle atTop (𝓝 0) := by
  refine middle_equivalent.symm.tendsto_nhds ?_
  have : Tendsto (fun n : ℕ => (2 / Real.pi) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have := this.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [div_div]

/-- **`s_n → 0`.**  (`share m` is `s_n` for `n = m + 1`.) -/
theorem share_tendsto_zero : Tendsto share atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (middle_tendsto_zero.comp (tendsto_add_atTop_nat 1))
    (fun m => (share_bounds m).1) (fun m => (share_bounds m).2)

end DegreeBound
