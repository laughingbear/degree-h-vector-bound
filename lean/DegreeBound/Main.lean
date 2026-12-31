/-
The final statements, collected in one place, and the list of axioms they use.

Dictionary (`n = m + 1`):
* `IsSimplicialPolytope x`   x lists the V vertices of a simplicial convex n-polytope
                             with the origin in its interior
* `facets x`                 its facets, as sets of vertex indices
* `GenPos y`                 any n of the vectors y are linearly independent
* `PolyGeneric x y u`        u is on no hyperplane spanned by the vectors of a ridge
* `polyDegree x y u`         the signed cone degree D
* `GenericObjective x c`     c separates the vertices of the polar
* `(lower x c F).card`       k_F, the number of neighbours of F lower than F
* `share m`                  s_n = limsup over V of (max |D|) / M(n,V)
-/
import DegreeBound.Limit
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

open Finset Filter Topology Matrix Asymptotics

namespace DegreeBound

variable {m V : ℕ} {x y : Fin V → Fin (m + 1) → ℝ} {u c : Fin (m + 1) → ℝ}

/-- **Theorem.**  `2^n |D| ≤ ∑_F C(n, k_F) ≤ f · C(n, ⌊n/2⌋)`. -/
theorem main_theorem (hx : IsSimplicialPolytope x) (hy : GenPos y) (hu : PolyGeneric x y u)
    (hc : GenericObjective x c) :
    2 ^ (m + 1) * |polyDegree x y u|
        ≤ ∑ F ∈ facets x, ((m + 1).choose (lower x c F).card : ℝ)
      ∧ ∑ F ∈ facets x, ((m + 1).choose (lower x c F).card : ℝ)
        ≤ (facets x).card * ((m + 1).choose ((m + 1) / 2) : ℝ) := by
  refine ⟨degree_le_sum_choose hx.toIsSimplicial hy hu hc, ?_⟩
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun F _ => ?_
  exact_mod_cast Nat.choose_le_middle _ _

/-- A generic objective always exists, so the theorem above is never empty. -/
theorem generic_objective_exists (x : Fin V → Fin (m + 1) → ℝ) :
    ∃ c, GenericObjective x c := exists_genericObjective x

/-- The hypotheses can be met for every `n ≥ 2` and `V ≥ n + 1`. -/
theorem instances_exist (hm : 1 ≤ m) (hV : m + 2 ≤ V) :
    ∃ (x y : Fin V → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ),
      IsSimplicialPolytope x ∧ GenPos y ∧ PolyGeneric x y u := by
  obtain ⟨x, hx⟩ := exists_simplicialPolytope hm hV
  obtain ⟨y, hy⟩ := exists_genPos m V
  obtain ⟨u, hu⟩ := exists_forall_ne_zero (boundary hx.toIsSimplicial).ridges
    (fun R => ridgeDet y R) (fun R hR =>
      ridgeDet_ne_zero_map hy (Manifold.card_ridge hR) (by omega))
  exact ⟨x, y, u, hx, hy, (generic_iff hy (boundary hx.toIsSimplicial) u).2 hu⟩

/-- Each `x i` really is a vertex: it is not in the convex hull of the others. -/
theorem is_vertex (hx : IsSimplicialPolytope x) (i : Fin V) :
    x i ∉ convexHull ℝ (x '' {j | j ≠ i}) := by
  intro h
  obtain ⟨F, hF, hi⟩ := hx.vertex i
  set z := polarVertex x F with hz
  have zi : z ⬝ᵥ x i = 1 := polarVertex_eq_one hF hi
  have zp := (polarVertex_spec hF).1
  rw [← hz] at zp
  -- the other points of the facet `F` lie strictly below a second hyperplane through `x i`
  set w : Fin (m + 1) → ℝ := z + coordVec x F i with hw
  have le : ∀ j, j ≠ i → j ∈ F → w ⬝ᵥ x j = 1 := by
    intro j hj hjF
    have : lam x F (x j) i = 0 := by
      refine lam_unique' (indep_facet hx.toIsSimplicial hF) (card_of_mem_facets hF)
        (c := fun k => if k = j then 1 else 0) ?_ hi |>.trans (if_neg hj.symm)
      simp [ite_smul, hjF]
    rw [hw, add_dotProduct, coordVec_dot hx.toIsSimplicial hF, this, add_zero]
    exact polarVertex_eq_one hF hjF
  have wi : w ⬝ᵥ x i = 2 := by
    have : lam x F (x i) i = 1 := by
      refine lam_unique' (indep_facet hx.toIsSimplicial hF) (card_of_mem_facets hF)
        (c := fun k => if k = i then 1 else 0) ?_ hi |>.trans (if_pos rfl)
      simp [ite_smul, hi]
    rw [hw, add_dotProduct, coordVec_dot hx.toIsSimplicial hF, this, zi]; norm_num
  -- `x i` would be a combination of points on the supporting hyperplane, so of points of `F`
  have key : x '' {j | j ≠ i} ⊆ {v | z ⬝ᵥ v < 1 ∨ (z ⬝ᵥ v = 1 ∧ w ⬝ᵥ v ≤ 1)} := by
    rintro _ ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le (zp j) with h1 | h1
    · exact Or.inl h1
    · have : j ∈ F := by
        rw [← (polarVertex_spec hF).2, mem_tight]; exact h1
      exact Or.inr ⟨h1, (le j hj this).le⟩
  have conv : Convex ℝ {v : Fin (m + 1) → ℝ | z ⬝ᵥ v < 1 ∨ (z ⬝ᵥ v = 1 ∧ w ⬝ᵥ v ≤ 1)} := by
    intro p hp q hq a b ha hb hab
    have ev : ∀ t : Fin (m + 1) → ℝ, t ⬝ᵥ (a • p + b • q) = a * (t ⬝ᵥ p) + b * (t ⬝ᵥ q) := by
      intro t; simp [dotProduct_add, dotProduct_smul]
    simp only [Set.mem_setOf_eq, ev] at hp hq ⊢
    have eb : b = 1 - a := by linarith
    rcases eq_or_lt_of_le ha with h0 | ha
    · have : b = 1 := by linarith
      simpa [← h0, this] using hq
    rcases eq_or_lt_of_le hb with h0 | hb
    · have : a = 1 := by linarith
      simpa [← h0, this] using hp
    have p1 : z ⬝ᵥ p ≤ 1 := hp.elim le_of_lt fun h => h.1.le
    have q1 : z ⬝ᵥ q ≤ 1 := hq.elim le_of_lt fun h => h.1.le
    have ap := mul_le_mul_of_nonneg_left p1 ha.le
    have bq := mul_le_mul_of_nonneg_left q1 hb.le
    rcases hp with hp | ⟨hp, hpw⟩
    · left
      have := mul_lt_mul_of_pos_left hp ha
      linarith
    rcases hq with hq | ⟨hq, hqw⟩
    · left
      have := mul_lt_mul_of_pos_left hq hb
      linarith
    right
    refine ⟨by rw [hp, hq]; linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left hpw ha.le
    have := mul_le_mul_of_nonneg_left hqw hb.le
    linarith
  rcases convexHull_min key conv h with h1 | ⟨_, h2⟩
  · linarith
  · linarith

/-- The cancellation lemma (Lemma 5 of the paper) for every polynomial of degree `< n - |A|`,
at every generic point. -/
theorem cancellation_polynomial (hy : GenPos y) (M : Manifold m V)
    (hu : Generic y M u) (A : Finset (Fin V)) (hA : A.card < m + 1)
    (p : MvPolynomial (Fin V) ℝ) (hp : p.totalDegree < m + 1 - A.card) :
    ∑ F ∈ M.star A, weight y M A u F * MvPolynomial.eval (lam y F u) p = 0 := by
  simp only [MvPolynomial.eval_eq, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  have hd' : d.sum (fun _ e => e) < m + 1 - A.card :=
    lt_of_le_of_lt (MvPolynomial.le_totalDegree hd) hp
  have key := cancellation hy M hu A (Finsupp.toMultiset d) (by
    rw [Finsupp.card_toMultiset]
    show A.card + d.sum (fun _ e => e) < m + 1
    omega)
  have prod : ∀ F, ((Finsupp.toMultiset d).map (lam y F u)).prod
      = ∏ i ∈ d.support, lam y F u i ^ d i := by
    intro F
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  have key' : ∑ F ∈ M.star A, weight y M A u F * ∏ i ∈ d.support, lam y F u i ^ d i = 0 := by
    rw [← key]
    exact sum_congr rfl fun F _ => by rw [prod F]
  have : ∑ F ∈ M.star A, weight y M A u F * (p.coeff d * ∏ i ∈ d.support, lam y F u i ^ d i)
      = p.coeff d * ∑ F ∈ M.star A, weight y M A u F * ∏ i ∈ d.support, lam y F u i ^ d i := by
    rw [mul_sum]
    exact sum_congr rfl fun F _ => by ring
  rw [this, key', mul_zero]

/-- **Corollary.**  `0 ≤ s_n ≤ 2^(-n) C(n,⌊n/2⌋) ~ sqrt(2/(π n))`, hence `s_n → 0`. -/
theorem corollary :
    (∀ m, 0 ≤ share m ∧ share m ≤ ((m + 1).choose ((m + 1) / 2) : ℝ) / 2 ^ (m + 1))
    ∧ (fun n : ℕ => (n.choose (n / 2) : ℝ) / 2 ^ n) ~[atTop]
        (fun n : ℕ => Real.sqrt (2 / (Real.pi * n)))
    ∧ Tendsto share atTop (𝓝 0) :=
  ⟨share_bounds, middle_equivalent, share_tendsto_zero⟩

end DegreeBound

#print axioms DegreeBound.main_theorem
#print axioms DegreeBound.degree_le_facets
#print axioms DegreeBound.polyDegree_indep
#print axioms DegreeBound.polyDegree_self
#print axioms DegreeBound.instances_exist
#print axioms DegreeBound.is_vertex
#print axioms DegreeBound.maxFacets_pos
#print axioms DegreeBound.cancellation_polynomial
#print axioms DegreeBound.corollary
