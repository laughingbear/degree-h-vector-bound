/-
Simplicial convex polytopes: their boundary is a coherently oriented
pseudomanifold, and a linear objective on the polar gives a restriction map.
Hence the main inequality for every simplicial convex polytope.
-/
import DegreeBound.Bound
import Mathlib.Analysis.Convex.Combination

open Finset Matrix

namespace DegreeBound

variable {m V : ℕ}

/-- `x : Fin V → ℝ^n` spans a simplicial convex polytope with the origin in its
interior: every supporting hyperplane `{v | z ⬝ v = 1}` meets the points `x i` in
a linearly independent set.  (Points that lie on no facet are allowed here; see
`IsVertexSet`.) -/
structure IsSimplicial (x : Fin V → Fin (m + 1) → ℝ) : Prop where
  origin_mem : (0 : Fin (m + 1) → ℝ) ∈ interior (convexHull ℝ (Set.range x))
  indep : ∀ z : Fin (m + 1) → ℝ, (∀ i, z ⬝ᵥ x i ≤ 1) →
    LinearIndependent ℝ (fun i : {i // z ⬝ᵥ x i = 1} => x i)

variable (x : Fin V → Fin (m + 1) → ℝ)

/-- `z` lies in the polar polytope. -/
def InPolar (z : Fin (m + 1) → ℝ) : Prop := ∀ i, z ⬝ᵥ x i ≤ 1

/-- The points on the hyperplane `z ⬝ v = 1`. -/
noncomputable def tight (z : Fin (m + 1) → ℝ) : Finset (Fin V) :=
  univ.filter fun i => z ⬝ᵥ x i = 1

/-- The facets: the sets of `n` points cut out by a supporting hyperplane. -/
noncomputable def facets : Finset (Finset (Fin V)) := by
  classical
  exact univ.filter fun F => F.card = m + 1 ∧ ∃ z, InPolar x z ∧ tight x z = F

variable {x}

lemma mem_tight {z : Fin (m + 1) → ℝ} {i} : i ∈ tight x z ↔ z ⬝ᵥ x i = 1 := by
  simp [tight]

lemma mem_facets {F} : F ∈ facets x ↔ F.card = m + 1 ∧ ∃ z, InPolar x z ∧ tight x z = F := by
  classical
  simp [facets]

lemma indep_tight (hx : IsSimplicial x) {z} (hz : InPolar x z) :
    LinearIndependent ℝ (fun i : tight x z => x i) := by
  have h := hx.indep z hz
  let f : {i // i ∈ tight x z} → {i // z ⬝ᵥ x i = 1} := fun i => ⟨i.1, mem_tight.1 i.2⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun s : {i // z ⬝ᵥ x i = 1} => s.1) h)
  exact h.comp f hf

lemma card_tight_le (hx : IsSimplicial x) {z} (hz : InPolar x z) :
    (tight x z).card ≤ m + 1 := by
  have := (indep_tight hx hz).fintype_card_le_finrank
  simpa using this

lemma indep_facet (hx : IsSimplicial x) {F} (hF : F ∈ facets x) :
    LinearIndependent ℝ (fun i : F => x i) := by
  obtain ⟨_, z, hz, rfl⟩ := mem_facets.1 hF
  exact indep_tight hx hz

lemma card_of_mem_facets {F} (hF : F ∈ facets x) : F.card = m + 1 := (mem_facets.1 hF).1

/-- The vertex of the polar belonging to the facet `F`. -/
noncomputable def polarVertex (x : Fin V → Fin (m + 1) → ℝ) (F : Finset (Fin V)) :
    Fin (m + 1) → ℝ := by
  classical
  exact if h : F ∈ facets x then Classical.choose (mem_facets.1 h).2 else 0

lemma polarVertex_spec {F} (hF : F ∈ facets x) :
    InPolar x (polarVertex x F) ∧ tight x (polarVertex x F) = F := by
  unfold polarVertex
  rw [dif_pos hF]
  exact Classical.choose_spec (mem_facets.1 hF).2

lemma polarVertex_eq_one {F} (hF : F ∈ facets x) {i} (hi : i ∈ F) :
    polarVertex x F ⬝ᵥ x i = 1 := by
  rw [← mem_tight, (polarVertex_spec hF).2]; exact hi

lemma polarVertex_lt_one {F} (hF : F ∈ facets x) {i} (hi : i ∉ F) :
    polarVertex x F ⬝ᵥ x i < 1 := by
  refine lt_of_le_of_ne ((polarVertex_spec hF).1 i) fun h => hi ?_
  rwa [← mem_tight, (polarVertex_spec hF).2] at h

lemma dot_expand (hx : IsSimplicial x) {F} (hF : F ∈ facets x) (z v : Fin (m + 1) → ℝ) :
    z ⬝ᵥ v = ∑ i ∈ F, lam x F v i * (z ⬝ᵥ x i) := by
  conv_lhs => rw [← sum_lam' (indep_facet hx hF) (card_of_mem_facets hF) v]
  rw [dotProduct_sum]
  exact sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]

/-- `z ⬝ v = z_F ⬝ v + ∑_{a ∈ F} lam_a(v) (z ⬝ x_a - 1)`. -/
lemma dot_sub_polarVertex (hx : IsSimplicial x) {F} (hF : F ∈ facets x)
    (z v : Fin (m + 1) → ℝ) :
    z ⬝ᵥ v - polarVertex x F ⬝ᵥ v = ∑ a ∈ F, lam x F v a * (z ⬝ᵥ x a - 1) := by
  rw [dot_expand hx hF z v, dot_expand hx hF (polarVertex x F) v, ← sum_sub_distrib]
  exact sum_congr rfl fun a ha => by rw [polarVertex_eq_one hF ha]; ring

/-- The vector `c` with `c ⬝ v = lam_a(v)`. -/
noncomputable def coordVec (x : Fin V → Fin (m + 1) → ℝ) (F : Finset (Fin V)) (a : Fin V) :
    Fin (m + 1) → ℝ := fun r => lam x F (Pi.single r 1) a

lemma coordVec_dot (hx : IsSimplicial x) {F} (hF : F ∈ facets x) (a : Fin V)
    (v : Fin (m + 1) → ℝ) : coordVec x F a ⬝ᵥ v = lam x F v a := by
  have hli := indep_facet hx hF
  have hc := card_of_mem_facets hF
  let f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => lam x F v a
      map_add' := fun v w => lam_add' hli hc v w a
      map_smul' := fun r v => lam_smul' hli hc r v a }
  have : f v = ∑ r, v r * coordVec x F a r := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]; rfl
  change _ = f v
  rw [this, dotProduct]
  exact sum_congr rfl fun r _ => mul_comm _ _

/-- Because `0` is interior, no nonzero linear functional is nonnegative on all
the points. -/
lemma exists_dot_neg (hx : IsSimplicial x) {c : Fin (m + 1) → ℝ} {v : Fin (m + 1) → ℝ}
    (hv : c ⬝ᵥ v ≠ 0) : ∃ i, c ⬝ᵥ x i < 0 := by
  by_contra h
  push Not at h
  have hsub : convexHull ℝ (Set.range x) ⊆ {w | 0 ≤ c ⬝ᵥ w} := by
    refine convexHull_min ?_ (convex_halfSpace_ge
      ⟨fun a b => dotProduct_add c a b, fun r a => dotProduct_smul r c a⟩ 0)
    rintro _ ⟨i, rfl⟩
    exact h i
  have h0 := interior_mono hsub hx.origin_mem
  have : ∀ᶠ t : ℝ in nhds 0, 0 ≤ c ⬝ᵥ (t • v) := by
    have hcont : Continuous fun t : ℝ => t • v := by fun_prop
    have := hcont.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
      (t := {w | 0 ≤ c ⬝ᵥ w}) (by
        rw [zero_smul]; exact mem_interior_iff_mem_nhds.1 h0)
    exact this
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 this
  have h1 := hb (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have h2 := hb (y := -(ε / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
  rw [dotProduct_smul, smul_eq_mul] at h1 h2
  have : c ⬝ᵥ v = 0 := by
    have : ε / 2 * (c ⬝ᵥ v) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  exact hv this

/-- Moving inside the polar from `z` in a direction `d` until a new point becomes
tight. -/
lemma exists_step (hx : IsSimplicial x) {z d v : Fin (m + 1) → ℝ} (hz : InPolar x z)
    (hd : ∀ i ∈ tight x z, d ⬝ᵥ x i ≤ 0) (hv : d ⬝ᵥ v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ InPolar x (z + t • d) ∧ (∃ b, b ∉ tight x z ∧ b ∈ tight x (z + t • d))
      ∧ (∀ s : ℝ, InPolar x (z + s • d) → s ≤ t) := by
  obtain ⟨i, hi⟩ := exists_dot_neg hx (c := -d) (v := v) (by rwa [neg_dotProduct, neg_ne_zero])
  rw [neg_dotProduct, neg_lt_zero] at hi
  set S := univ.filter fun i => 0 < d ⬝ᵥ x i with hS
  have hSne : S.Nonempty := ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  obtain ⟨b, hb, hmin⟩ := exists_min_image S (fun i => (1 - z ⬝ᵥ x i) / (d ⬝ᵥ x i)) hSne
  set t := (1 - z ⬝ᵥ x b) / (d ⬝ᵥ x b) with ht
  have hbd : 0 < d ⬝ᵥ x b := (mem_filter.1 hb).2
  have hbz : b ∉ tight x z := fun h => not_le.2 hbd (hd b h)
  have hzb : z ⬝ᵥ x b < 1 := lt_of_le_of_ne (hz b) fun h => hbz (mem_tight.2 h)
  have ht0 : 0 < t := div_pos (by linarith) hbd
  have ev : ∀ (s : ℝ) i, (z + s • d) ⬝ᵥ x i = z ⬝ᵥ x i + s * (d ⬝ᵥ x i) := by
    intro s i; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have htb : (z + t • d) ⬝ᵥ x b = 1 := by
    rw [ev, ht, div_mul_cancel₀ _ hbd.ne']; ring
  refine ⟨t, ht0, fun j => ?_, ⟨b, hbz, mem_tight.2 htb⟩, fun s hs => ?_⟩
  · rw [ev]
    rcases le_or_gt (d ⬝ᵥ x j) 0 with h | h
    · have := hz j
      have := mul_nonpos_of_nonneg_of_nonpos ht0.le h
      linarith
    · have := hmin j (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [le_div_iff₀ h] at this
      linarith
  · have := hs b
    rw [ev] at this
    rw [ht, le_div_iff₀ hbd]
    linarith

/-- Every point of the polar can be moved to a polar vertex keeping its tight
points tight.  In particular facets exist. -/
lemma exists_facet_ge (hx : IsSimplicial x) {z} (hz : InPolar x z) :
    ∃ F ∈ facets x, tight x z ⊆ F := by
  induction hk : m + 1 - (tight x z).card using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    have hle := card_tight_le hx hz
    rcases eq_or_lt_of_le hle with h | h
    · exact ⟨tight x z, mem_facets.2 ⟨h, z, hz, rfl⟩, Subset.rfl⟩
    -- a nonzero direction orthogonal to all tight points
    let f : (Fin (m + 1) → ℝ) →ₗ[ℝ] (tight x z → ℝ) :=
      LinearMap.pi fun i =>
        { toFun := fun d => d ⬝ᵥ x i.1
          map_add' := fun a b => add_dotProduct a b _
          map_smul' := fun r a => smul_dotProduct r a _ }
    have : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simpa using h
    obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 this
    have hd' : ∀ i ∈ tight x z, d ⬝ᵥ x i = 0 := fun i hi => congr_fun hd ⟨i, hi⟩
    have hdd : d ⬝ᵥ d ≠ 0 := fun h => hd0 (dotProduct_self_eq_zero.1 h)
    obtain ⟨t, _, hz', ⟨b, hb, hbt⟩, _⟩ := exists_step hx hz (fun i hi => (hd' i hi).le) hdd
    have sub : tight x z ⊆ tight x (z + t • d) := by
      intro i hi
      rw [mem_tight, add_dotProduct, smul_dotProduct, hd' i hi, smul_zero, add_zero]
      exact mem_tight.1 hi
    have lt : (tight x z).card < (tight x (z + t • d)).card :=
      card_lt_card ⟨sub, fun h => hb (h hbt)⟩
    have := card_tight_le hx hz'
    obtain ⟨F, hF, hsub⟩ := ih _ (by omega) hz' rfl
    exact ⟨F, hF, sub.trans hsub⟩

lemma facets_nonempty (hx : IsSimplicial x) : (facets x).Nonempty := by
  have : InPolar x 0 := fun i => by rw [zero_dotProduct]; exact zero_le_one
  obtain ⟨F, hF, _⟩ := exists_facet_ge hx this
  exact ⟨F, hF⟩

/-- Each ridge of a facet lies in exactly one other facet. -/
lemma other_facet (hx : IsSimplicial x) {F} (hF : F ∈ facets x) {a} (ha : a ∈ F) :
    ∃! G, G ∈ facets x ∧ G ≠ F ∧ F.erase a ⊆ G := by
  have hli := indep_facet hx hF
  have hc := card_of_mem_facets hF
  set z := polarVertex x F with hz
  set d := -coordVec x F a with hd
  have dv : ∀ v, d ⬝ᵥ v = -lam x F v a := by
    intro v; rw [hd, neg_dotProduct, coordVec_dot hx hF]
  have coordF : ∀ i ∈ F, lam x F (x i) a = if a = i then 1 else 0 := by
    intro i hi
    refine lam_unique' hli hc (c := fun j => if j = i then 1 else 0) ?_ ha
    simp [ite_smul, hi]
  have tz : tight x z = F := (polarVertex_spec hF).2
  have hda : d ⬝ᵥ x a = -1 := by rw [dv, coordF a ha, if_pos rfl]
  have hdR : ∀ i ∈ F.erase a, d ⬝ᵥ x i = 0 := by
    intro i hi
    rw [mem_erase] at hi
    rw [dv, coordF i hi.2, if_neg hi.1.symm, neg_zero]
  have hdF : ∀ i ∈ tight x z, d ⬝ᵥ x i ≤ 0 := by
    intro i hi
    rw [tz] at hi
    by_cases h : i = a
    · rw [h, hda]; norm_num
    · exact (hdR i (mem_erase.2 ⟨h, hi⟩)).le
  obtain ⟨t, ht, hz', ⟨b, hb, hbt⟩, hmax⟩ :=
    exists_step hx (polarVertex_spec hF).1 hdF (v := x a) (by rw [hda]; norm_num)
  set z' := z + t • d with hz'd
  have ev : ∀ (s : ℝ) v, (z + s • d) ⬝ᵥ v = z ⬝ᵥ v + s * (d ⬝ᵥ v) := by
    intro s v; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [tz] at hb
  have R_sub : F.erase a ⊆ tight x z' := by
    intro i hi
    rw [mem_tight, hz'd, ev, hdR i hi, mul_zero, add_zero]
    exact polarVertex_eq_one hF (mem_of_mem_erase hi)
  have hbR : b ∉ F.erase a := fun h => hb (mem_of_mem_erase h)
  have tz' : tight x z' = insert b (F.erase a) := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hbt R_sub) ?_
    have := card_tight_le hx hz'
    rw [card_insert_of_notMem hbR, card_erase_of_mem ha]
    omega
  have hG : tight x z' ∈ facets x := by
    refine mem_facets.2 ⟨?_, z', hz', rfl⟩
    rw [tz', card_insert_of_notMem hbR, card_erase_of_mem ha, hc]; omega
  refine ⟨tight x z', ⟨hG, fun h => hb (h ▸ hbt), R_sub⟩, ?_⟩
  rintro G ⟨hG', hGF, hsub⟩
  set w := polarVertex x G with hw
  set s := 1 - w ⬝ᵥ x a with hs
  have wz : w = z + s • d := by
    refine dotProduct_eq _ _ fun v => ?_
    have h := dot_sub_polarVertex hx hF w v
    rw [← hz, sum_eq_single a] at h
    · rw [ev, dv, hs]; linear_combination h
    · intro i hi hia
      rw [polarVertex_eq_one hG' (hsub (mem_erase.2 ⟨hia, hi⟩)), sub_self, mul_zero]
    · exact fun h => absurd ha h
  have s0 : 0 ≤ s := by
    have := (polarVertex_spec hG').1 a
    rw [← hw] at this; linarith
  have sne : s ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at wz
    apply hGF
    rw [← (polarVertex_spec hG').2, ← hw, wz, tz]
  have spos : 0 < s := lt_of_le_of_ne s0 sne.symm
  have st : s ≤ t := hmax s (wz ▸ (polarVertex_spec hG').1)
  have : s = t := by
    by_contra hne
    have lt : s < t := lt_of_le_of_ne st hne
    have : tight x w ⊆ F.erase a := by
      intro i hi
      rw [mem_tight, wz, ev] at hi
      have h1 := hz' i
      rw [hz'd, ev] at h1
      have h2 := (polarVertex_spec hF).1 i
      rw [← hz] at h2
      have hd0 : d ⬝ᵥ x i ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_lt_mul_of_pos_right lt h
        linarith
      have hzi : z ⬝ᵥ x i = 1 := by
        have := mul_nonpos_of_nonneg_of_nonpos s0 hd0
        linarith
      have hiF : i ∈ F := tz ▸ mem_tight.2 hzi
      refine mem_erase.2 ⟨fun h => ?_, hiF⟩
      rw [hzi, h, hda] at hi
      linarith
    have h1 := card_le_card this
    rw [(polarVertex_spec hG').2, card_of_mem_facets hG', card_erase_of_mem ha, hc] at h1
    omega
  rw [← (polarVertex_spec hG').2, ← hw, wz, this]

/-- Neighbouring facets lie on opposite sides of their common ridge. -/
lemma lam_neighbour_neg (hx : IsSimplicial x) {F G} (hF : F ∈ facets x)
    (hG : G ∈ facets x) {a b} (ha : a ∈ F) (hb : b ∈ G) (hne : F ≠ G)
    (h : F.erase a = G.erase b) : lam x F (x b) a < 0 := by
  have hbF : b ∉ F := by
    intro hbF
    apply hne
    have hbR : b ∉ F.erase a := by rw [h]; exact notMem_erase b G
    have : b = a := by
      by_contra hne
      exact hbR (mem_erase.2 ⟨hne, hbF⟩)
    rw [← insert_erase ha, h, ← this, insert_erase hb]
  have haG : a ∉ G := by
    intro haG
    apply hne
    have haR : a ∉ G.erase b := by rw [← h]; exact notMem_erase a F
    have : a = b := by
      by_contra hne
      exact haR (mem_erase.2 ⟨hne, haG⟩)
    rw [← insert_erase hb, ← h, ← this, insert_erase ha]
  have e := dot_sub_polarVertex hx hF (polarVertex x G) (x b)
  rw [sum_eq_single a] at e
  · rw [polarVertex_eq_one hG hb] at e
    have h1 := polarVertex_lt_one hF hbF
    have h2 := polarVertex_lt_one hG haG
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hc
      (show polarVertex x G ⬝ᵥ x a - 1 ≤ 0 by linarith)
    linarith
  · intro i hi hia
    have : i ∈ G := mem_of_mem_erase (h ▸ mem_erase.2 ⟨hia, hi⟩)
    rw [polarVertex_eq_one hG this, sub_self, mul_zero]
  · exact fun h => absurd ha h

/-- The orientation of the boundary: the sign of the determinant of the vertices
of the facet, in increasing order. -/
noncomputable def orient (x : Fin V → Fin (m + 1) → ℝ) (F : Finset (Fin V)) : ℝ :=
  (SignType.sign (mat x F).det : ℝ)

/-- The boundary of a simplicial convex polytope as an oriented pseudomanifold. -/
noncomputable def boundary (hx : IsSimplicial x) : Manifold m V where
  facets := facets x
  card_facet _ hF := card_of_mem_facets hF
  other _ hF _ ha := other_facet hx hF ha
  eps := orient x
  eps_unit F hF :=
    sign_unit (det_mat_ne_zero' (indep_facet hx hF) (card_of_mem_facets hF))
  coherent F hF G hG a ha b hb hne h := by
    set R := F.erase a with hR
    have hRc : R.card = m := by
      rw [card_erase_of_mem ha, card_of_mem_facets hF]; rfl
    have haR : a ∉ R := notMem_erase a F
    have hbR : b ∉ R := by rw [h]; exact notMem_erase b G
    have eF : insert a R = F := insert_erase ha
    have eG : insert b R = G := by rw [h]; exact insert_erase hb
    have hliF : LinearIndependent ℝ (fun i : (insert a R : Finset (Fin V)) => x i) := by
      rw [eF]; exact indep_facet hx hF
    have key := ridgeDet_eq_lam' (y := x) hRc haR hliF (x b)
    rw [eF] at key
    have neg := lam_neighbour_neg hx hF hG ha hb hne h
    have dF : (mat x F).det = (-1) ^ (pos R a + m) * ridgeDet x R (x a) := by
      conv_lhs => rw [← eF]
      exact det_mat_insert hRc haR
    have dG : (mat x G).det = (-1) ^ (pos R b + m) * ridgeDet x R (x b) := by
      conv_lhs => rw [← eG]
      exact det_mat_insert hRc hbR
    have sn : SignType.sign (-1 : ℝ) = -1 := by simp
    have sq : ∀ k : ℕ, ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
      intro k; rw [← mul_pow]; simp
    unfold orient
    rw [← h, dF, dG, key]
    simp only [sign_mul, sign_pow, sn, sign_neg neg, pow_add, SignType.coe_mul,
      SignType.coe_pow, SignType.coe_neg_one]
    linear_combination
      ((-1 : ℝ) ^ m * (SignType.sign (ridgeDet x R (x a)) : ℝ)) * sq (pos R a)
      - ((-1 : ℝ) ^ m * (SignType.sign (ridgeDet x R (x a)) : ℝ)) * sq (pos R b)

/-! ### The objective on the polar -/

/-- A linear objective `c` is generic if it takes different values on the
vertices of the polar. -/
def GenericObjective (x : Fin V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → ℝ) : Prop :=
  Set.InjOn (fun F => polarVertex x F ⬝ᵥ c) ↑(facets x)

lemma polarVertex_injOn : Set.InjOn (polarVertex x) ↑(facets x) := by
  intro F hF G hG h
  rw [← (polarVertex_spec hF).2, ← (polarVertex_spec hG).2, h]

lemma exists_genericObjective (x : Fin V → Fin (m + 1) → ℝ) :
    ∃ c, GenericObjective x c := by
  classical
  let fam : Finset (Fin V) × Finset (Fin V) → ((Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) := fun q =>
    { toFun := fun c => (polarVertex x q.1 - polarVertex x q.2) ⬝ᵥ c
      map_add' := fun a b => dotProduct_add _ a b
      map_smul' := fun r a => dotProduct_smul r _ a }
  obtain ⟨c, hc⟩ := exists_forall_ne_zero
    ((facets x ×ˢ facets x).filter fun q => q.1 ≠ q.2) fam (by
      intro q hq h
      rw [mem_filter, mem_product] at hq
      apply hq.2
      refine polarVertex_injOn hq.1.1 hq.1.2 (sub_eq_zero.1 ?_)
      refine dotProduct_self_eq_zero.1 ?_
      exact LinearMap.congr_fun h _)
  refine ⟨c, fun F hF G hG h => ?_⟩
  by_contra hne
  apply hc (F, G) (mem_filter.2 ⟨mem_product.2 ⟨hF, hG⟩, hne⟩)
  show (polarVertex x F - polarVertex x G) ⬝ᵥ c = 0
  rw [sub_dotProduct]
  exact sub_eq_zero.2 h

/-- The neighbours of `F` (across the ridge `F \ a`) that are lower than `F` in
the objective, recorded by the dropped vertex `a`.  Its size is `k_F`. -/
noncomputable def lower (x : Fin V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → ℝ)
    (F : Finset (Fin V)) : Finset (Fin V) := by
  classical
  exact F.filter fun a => ∃ G ∈ facets x, G ≠ F ∧ F.erase a ⊆ G ∧
    polarVertex x G ⬝ᵥ c < polarVertex x F ⬝ᵥ c

/-- A neighbour is lower exactly when the coordinate of `c` is positive. -/
lemma mem_lower_iff (hx : IsSimplicial x) {c F} (hF : F ∈ facets x) {a} :
    a ∈ lower x c F ↔ a ∈ F ∧ 0 < lam x F c a := by
  classical
  unfold lower
  rw [mem_filter]
  refine and_congr_right fun ha => ?_
  have diff : ∀ G ∈ facets x, G ≠ F → F.erase a ⊆ G →
      (polarVertex x G ⬝ᵥ c < polarVertex x F ⬝ᵥ c ↔ 0 < lam x F c a) := by
    intro G hG hne hsub
    have e := dot_sub_polarVertex hx hF (polarVertex x G) c
    rw [sum_eq_single a] at e
    · have haG : a ∉ G := by
        intro haG
        apply hne
        refine (eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm
        · by_cases h : i = a
          · rw [h]; exact haG
          · exact hsub (mem_erase.2 ⟨h, hi⟩)
        · rw [card_of_mem_facets hF, card_of_mem_facets hG]
      have h2 := polarVertex_lt_one hG haG
      constructor
      · intro h
        by_contra hc
        push Not at hc
        have := mul_nonneg_of_nonpos_of_nonpos hc
          (show polarVertex x G ⬝ᵥ x a - 1 ≤ 0 by linarith)
        linarith
      · intro h
        have := mul_neg_of_pos_of_neg h (show polarVertex x G ⬝ᵥ x a - 1 < 0 by linarith)
        linarith
    · intro i hi hia
      rw [polarVertex_eq_one hG (hsub (mem_erase.2 ⟨hia, hi⟩)), sub_self, mul_zero]
    · exact fun h => absurd ha h
  constructor
  · rintro ⟨G, hG, hne, hsub, h⟩
    exact (diff G hG hne hsub).1 h
  · intro h
    obtain ⟨G, ⟨hG, hne, hsub⟩, _⟩ := other_facet hx hF ha
    exact ⟨G, hG, hne, hsub, (diff G hG hne hsub).2 h⟩

/-- **The polar order gives a restriction map.** -/
noncomputable def polarRestriction (hx : IsSimplicial x) {c} (hc : GenericObjective x c) :
    Restriction (boundary hx) where
  I := lower x c
  h F := polarVertex x F ⬝ᵥ c
  sub F _ := by
    classical
    exact filter_subset _ _
  inj := hc
  first F hF G hG hsub := by
    have e := dot_sub_polarVertex hx hF (polarVertex x G) c
    have : 0 ≤ ∑ a ∈ F, lam x F c a * (polarVertex x G ⬝ᵥ x a - 1) := by
      refine sum_nonneg fun a ha => ?_
      by_cases h : 0 < lam x F c a
      · rw [polarVertex_eq_one hG (hsub ((mem_lower_iff hx hF).2 ⟨ha, h⟩)), sub_self, mul_zero]
      · refine mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) ?_
        have := (polarVertex_spec hG).1 a
        linarith
    linarith
  last F hF G hG hsub := by
    have e := dot_sub_polarVertex hx hF (polarVertex x G) c
    have : ∑ a ∈ F, lam x F c a * (polarVertex x G ⬝ᵥ x a - 1) ≤ 0 := by
      refine sum_nonpos fun a ha => ?_
      by_cases h : 0 < lam x F c a
      · refine mul_nonpos_of_nonneg_of_nonpos h.le ?_
        have := (polarVertex_spec hG).1 a
        linarith
      · have : a ∈ F \ lower x c F :=
          mem_sdiff.2 ⟨ha, fun h' => h ((mem_lower_iff hx hF).1 h').2⟩
        rw [polarVertex_eq_one hG (hsub this), sub_self, mul_zero]
    linarith

/-! ### The theorem for polytopes -/

/-- The signed cone degree of the vectors `y` on the boundary of the polytope `x`,
at the direction `u`. -/
noncomputable def polyDegree (x y : Fin V → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  ∑ F ∈ (facets x).filter (fun F => ∀ i ∈ F, 0 < lam y F u i),
    orient x F * (SignType.sign (mat y F).det : ℝ)

/-- `u` lies on no hyperplane spanned by the vectors of a ridge. -/
def PolyGeneric (x y : Fin V → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) : Prop :=
  ∀ F ∈ facets x, ∀ i ∈ F, lam y F u i ≠ 0

variable {y : Fin V → Fin (m + 1) → ℝ} {u u' : Fin (m + 1) → ℝ}

/-- The degree does not depend on the generic direction. -/
theorem polyDegree_indep (hx : IsSimplicial x) (hy : GenPos y)
    (hu : PolyGeneric x y u) (hu' : PolyGeneric x y u') :
    polyDegree x y u = polyDegree x y u' :=
  degree_indep hy (boundary hx) hu hu'

/-- **Main theorem, first inequality**: `2^n |D| ≤ ∑_F C(n, k_F)`. -/
theorem degree_le_sum_choose (hx : IsSimplicial x) (hy : GenPos y)
    (hu : PolyGeneric x y u) {c} (hc : GenericObjective x c) :
    2 ^ (m + 1) * |polyDegree x y u|
      ≤ ∑ F ∈ facets x, ((m + 1).choose (lower x c F).card : ℝ) :=
  abstract_bound hy (boundary hx) (polarRestriction hx hc) hu

/-- **Main theorem**: `2^n |D| ≤ f · C(n, ⌊n/2⌋)`. -/
theorem degree_le_facets (hx : IsSimplicial x) (hy : GenPos y) (hu : PolyGeneric x y u) :
    2 ^ (m + 1) * |polyDegree x y u|
      ≤ (facets x).card * ((m + 1).choose ((m + 1) / 2) : ℝ) := by
  obtain ⟨c, hc⟩ := exists_genericObjective x
  exact abstract_bound_card hy (boundary hx) (polarRestriction hx hc) hu

/-- Sanity check of the definitions: the identity map of the boundary (`y = x`)
has degree `1`. -/
theorem polyDegree_self (hx : IsSimplicial x) (hu : PolyGeneric x x u) :
    polyDegree x x u = 1 := by
  -- the facet whose polar vertex is highest in the direction `u` contains `u`
  obtain ⟨F, hF, hmax⟩ := exists_max_image (facets x) (fun F => polarVertex x F ⬝ᵥ u)
    (facets_nonempty hx)
  have pos : ∀ a ∈ F, 0 < lam x F u a := by
    intro a ha
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hu F hF a ha).symm
    obtain ⟨G, ⟨hG, hne, hsub⟩, _⟩ := other_facet hx hF ha
    have e := dot_sub_polarVertex hx hF (polarVertex x G) u
    rw [sum_eq_single a] at e
    · have haG : a ∉ G := by
        intro haG
        apply hne
        refine (eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm
        · by_cases h : i = a
          · rw [h]; exact haG
          · exact hsub (mem_erase.2 ⟨h, hi⟩)
        · rw [card_of_mem_facets hF, card_of_mem_facets hG]
      have h2 := polarVertex_lt_one hG haG
      have := mul_pos_of_neg_of_neg h (show polarVertex x G ⬝ᵥ x a - 1 < 0 by linarith)
      have := hmax G hG
      linarith
    · intro i hi hia
      rw [polarVertex_eq_one hG (hsub (mem_erase.2 ⟨hia, hi⟩)), sub_self, mul_zero]
    · exact fun h => absurd ha h
  have only : ∀ G ∈ facets x, (∀ a ∈ G, 0 < lam x G u a) → G = F := by
    intro G hG hpos
    have e := dot_sub_polarVertex hx hG (polarVertex x F) u
    have nonpos : ∀ a ∈ G, lam x G u a * (polarVertex x F ⬝ᵥ x a - 1) ≤ 0 := by
      intro a ha
      have := (polarVertex_spec hF).1 a
      exact mul_nonpos_of_nonneg_of_nonpos (hpos a ha).le (by linarith)
    have zero : ∑ a ∈ G, lam x G u a * (polarVertex x F ⬝ᵥ x a - 1) = 0 := by
      have := hmax G hG
      have := sum_nonpos nonpos
      linarith
    have sub : G ⊆ F := by
      intro a ha
      have h := (sum_eq_zero_iff_of_nonpos nonpos).1 zero a ha
      have h' := (mul_eq_zero.1 h).resolve_left (hpos a ha).ne'
      rw [← (polarVertex_spec hF).2, mem_tight]
      linarith
    exact eq_of_subset_of_card_le sub
      (by rw [card_of_mem_facets hF, card_of_mem_facets hG])
  have : (facets x).filter (fun F => ∀ i ∈ F, 0 < lam x F u i) = {F} := by
    ext G
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => only G h.1 h.2, fun h => h ▸ ⟨hF, pos⟩⟩
  rw [polyDegree, this, sum_singleton, orient]
  have := det_mat_ne_zero' (indep_facet hx hF) (card_of_mem_facets hF)
  rcases sign_unit this with h | h <;> rw [h] <;> norm_num

end DegreeBound
