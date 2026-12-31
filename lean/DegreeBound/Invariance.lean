/-
The degree does not depend on the generic direction (wall crossing along a
segment).  In particular `degree (-u) = degree u`.
-/
import DegreeBound.Basic
import Mathlib.Algebra.Module.Submodule.Union

open Finset Filter Topology

namespace DegreeBound

variable {m V : ℕ} {y : Fin V → Fin (m + 1) → ℝ}

/-- All ridges of the pseudomanifold. -/
def Manifold.ridges (M : Manifold m V) : Finset (Finset (Fin V)) :=
  M.facets.biUnion fun F => F.image fun a => F.erase a

lemma Manifold.mem_ridges {M : Manifold m V} {R} :
    R ∈ M.ridges ↔ ∃ F ∈ M.facets, ∃ a ∈ F, F.erase a = R := by
  simp [Manifold.ridges]

lemma Manifold.card_ridge {M : Manifold m V} {R} (hR : R ∈ M.ridges) : R.card = m := by
  obtain ⟨F, hF, a, ha, rfl⟩ := Manifold.mem_ridges.1 hR
  exact M.card_erase hF ha

/-- A finite family of nonzero linear functionals has a common non-zero point. -/
lemma exists_forall_ne_zero {ι : Type*} (s : Finset ι)
    (f : ι → (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ v, ∀ i ∈ s, f i v ≠ 0 := by
  have : ∀ i : s, LinearMap.ker (f i) ≠ ⊤ := fun i h =>
    hf i i.2 (LinearMap.ker_eq_top.1 h)
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ this
  exact ⟨v, fun i hi => by simpa using hv ⟨i, hi⟩⟩

lemma ridgeDet_ne_zero_map (hy : GenPos y) {R : Finset (Fin V)} (hR : R.card = m)
    (hV : m < V) : ridgeDet y R ≠ 0 := by
  have : ∃ a, a ∉ R := by
    by_contra h
    push Not at h
    have : (univ : Finset (Fin V)) ⊆ R := fun a _ => h a
    have := card_le_card this
    simp at this; omega
  obtain ⟨a, ha⟩ := this
  intro h
  exact ridgeDet_ne_zero hy hR ha (by rw [h]; rfl)

/-- Distinct ridges span distinct hyperplanes: the functional
`L_R(u) L_R' - L_R'(u) L_R` is not zero. -/
lemma sep_ne_zero (hy : GenPos y) {R R' : Finset (Fin V)} (hR : R.card = m)
    (hR' : R'.card = m) (hne : R ≠ R') {u} (hu : ridgeDet y R' u ≠ 0) :
    ridgeDet y R u • ridgeDet y R' - ridgeDet y R' u • ridgeDet y R ≠ 0 := by
  have : ¬ R' ⊆ R := fun h => hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨i, hi', hi⟩ := not_subset.1 this
  intro h
  have := LinearMap.congr_fun h (y i)
  simp [ridgeDet_of_mem hR' hi'] at this
  rcases this with h1 | h1
  · exact hu h1
  · exact ridgeDet_ne_zero hy hR hi h1

lemma generic_iff (hy : GenPos y) (M : Manifold m V) (u : Fin (m + 1) → ℝ) :
    Generic y M u ↔ ∀ R ∈ M.ridges, ridgeDet y R u ≠ 0 := by
  have key : ∀ F ∈ M.facets, ∀ a ∈ F,
      (lam y F u a ≠ 0 ↔ ridgeDet y (F.erase a) u ≠ 0) := by
    intro F hF a ha
    have h1 := M.card_erase hF ha
    have h2 : a ∉ F.erase a := notMem_erase a F
    rw [ridgeDet_eq_lam hy h1 h2 u, insert_erase ha]
    exact ⟨fun h => mul_ne_zero h (ridgeDet_ne_zero hy h1 h2), left_ne_zero_of_mul⟩
  constructor
  · intro h R hR
    obtain ⟨F, hF, a, ha, rfl⟩ := Manifold.mem_ridges.1 hR
    exact (key F hF a ha).1 (h F hF a ha)
  · intro h F hF a ha
    exact (key F hF a ha).2 (h _ (Manifold.mem_ridges.2 ⟨F, hF, a, ha, rfl⟩))

lemma generic_neg (hy : GenPos y) {M : Manifold m V} {u} (hu : Generic y M u) :
    Generic y M (-u) := by
  rw [generic_iff hy] at hu ⊢
  intro R hR
  simpa using hu R hR

/-- `sum over contributing facets`, written with an indicator. -/
lemma degree_eq_sum_ite (M : Manifold m V) (u : Fin (m + 1) → ℝ) :
    degree y M u = ∑ F ∈ M.facets, if (∀ i ∈ F, 0 < lam y F u i) then chi y M F else 0 := by
  rw [degree, sum_filter]

lemma eventually_pos_iff {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ s in 𝓝 t, (0 < f s ↔ 0 < f t) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.eventually_lt_const h] with s hs
    exact ⟨fun h' => absurd (lt_trans h' hs) (lt_irrefl _),
      fun h' => absurd (lt_trans h' h) (lt_irrefl _)⟩
  · filter_upwards [hf.eventually_const_lt h] with s hs
    exact ⟨fun _ => h, fun _ => hs⟩

lemma continuousAt_lam (hy : GenPos y) {F : Finset (Fin V)} (hF : F.card = m + 1)
    (u w : Fin (m + 1) → ℝ) (i : Fin V) (t : ℝ) :
    ContinuousAt (fun s : ℝ => lam y F ((1 - s) • u + s • w) i) t := by
  have : (fun s : ℝ => lam y F ((1 - s) • u + s • w) i)
      = fun s => (1 - s) * lam y F u i + s * lam y F w i := by
    funext s; rw [lam_add hy hF, lam_smul hy hF, lam_smul hy hF]
  rw [this]; fun_prop

/-- The two facets at a ridge together contribute the same amount on both sides
of the ridge. -/
lemma two_terms {τ₁ τ₂ D s : ℝ} (h1 : τ₁ = 1 ∨ τ₁ = -1) (h2 : τ₂ = 1 ∨ τ₂ = -1)
    (hD : D ≠ 0) :
    (if 0 < τ₁ * D then s * τ₁ else 0) + (if 0 < τ₂ * D then (-s) * τ₂ else 0)
      = s * (τ₁ - τ₂) / 2 := by
  rcases lt_or_gt_of_ne hD with hD | hD <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;>
    simp [hD, hD.not_gt] <;> ring

lemma sign_unit {x : ℝ} (hx : x ≠ 0) :
    (SignType.sign x : ℝ) = 1 ∨ (SignType.sign x : ℝ) = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · right; simp [h]
  · left; simp [h]

lemma chi_insert (M : Manifold m V) {R : Finset (Fin V)} (hR : R.card = m)
    {a : Fin V} (ha : a ∉ R) :
    chi y M (insert a R) = (M.eps (insert a R) * (-1) ^ pos R a) *
      ((-1) ^ m * (SignType.sign (ridgeDet y R (y a)) : ℝ)) := by
  unfold chi
  rw [det_mat_insert hR ha, sign_mul, sign_pow]
  have : SignType.sign (-1 : ℝ) = -1 := by simp
  rw [this, pow_add]
  push_cast
  simp only [SignType.coe_one, one_pow, mul_one, one_mul]
  try ring

/-- Near any point of a generic segment, the degree is constant off that point. -/
lemma degree_eventually_const (hy : GenPos y) (M : Manifold m V)
    {u w : Fin (m + 1) → ℝ} (hu : Generic y M u)
    (hsep : ∀ R ∈ M.ridges, ∀ R' ∈ M.ridges, R ≠ R' →
      ridgeDet y R u * ridgeDet y R' w - ridgeDet y R' u * ridgeDet y R w ≠ 0)
    (τ : ℝ) :
    ∃ c, ∀ᶠ t in 𝓝[≠] τ, degree y M ((1 - t) • u + t • w) = c := by
  set p : ℝ → Fin (m + 1) → ℝ := fun t => (1 - t) • u + t • w with hp
  have hL : ∀ R t, ridgeDet y R (p t)
      = (1 - t) * ridgeDet y R u + t * ridgeDet y R w := by
    intro R t; simp [hp]
  have hu' := (generic_iff hy M u).1 hu
  -- a facet none of whose ridges passes through `p τ` has locally constant indicator
  have stable : ∀ F ∈ M.facets, (∀ i ∈ F, lam y F (p τ) i ≠ 0) →
      ∀ᶠ t in 𝓝 τ, ((∀ i ∈ F, 0 < lam y F (p t) i) ↔ (∀ i ∈ F, 0 < lam y F (p τ) i)) := by
    intro F hF h0
    have : ∀ᶠ t in 𝓝 τ, ∀ i ∈ F, (0 < lam y F (p t) i ↔ 0 < lam y F (p τ) i) := by
      rw [eventually_all_finset]
      intro i hi
      exact eventually_pos_iff (continuousAt_lam hy (M.card_facet F hF) u w i τ) (h0 i hi)
    filter_upwards [this] with t ht
    exact forall₂_congr ht
  have key : ∀ F ∈ M.facets, ∀ i ∈ F, ridgeDet y (F.erase i) (p τ) ≠ 0 →
      lam y F (p τ) i ≠ 0 := by
    intro F hF i hi h h0
    apply h
    rw [ridgeDet_eq_lam hy (M.card_erase hF hi) (notMem_erase i F), insert_erase hi, h0,
      zero_mul]
  by_cases hwall : ∃ R ∈ M.ridges, ridgeDet y R (p τ) = 0
  swap
  · push Not at hwall
    refine ⟨degree y M (p τ), ?_⟩
    apply eventually_nhdsWithin_of_eventually_nhds
    have : ∀ᶠ t in 𝓝 τ, ∀ F ∈ M.facets,
        ((∀ i ∈ F, 0 < lam y F (p t) i) ↔ (∀ i ∈ F, 0 < lam y F (p τ) i)) := by
      rw [eventually_all_finset]
      intro F hF
      exact stable F hF fun i hi => key F hF i hi
        (hwall _ (Manifold.mem_ridges.2 ⟨F, hF, i, hi, rfl⟩))
    filter_upwards [this] with t ht
    show degree y M (p t) = degree y M (p τ)
    rw [degree_eq_sum_ite, degree_eq_sum_ite]
    exact sum_congr rfl fun F hF => if_congr (ht F hF) rfl rfl
  obtain ⟨R, hR, h0⟩ := hwall
  have hRc := Manifold.card_ridge hR
  have other_ne : ∀ R' ∈ M.ridges, R' ≠ R → ridgeDet y R' (p τ) ≠ 0 := by
    intro R' hR' hne h0'
    apply hsep R hR R' hR' hne.symm
    rw [hL] at h0 h0'
    have h1 : τ * (ridgeDet y R u * ridgeDet y R' w - ridgeDet y R' u * ridgeDet y R w) = 0 := by
      linear_combination (ridgeDet y R u) * h0' - (ridgeDet y R' u) * h0
    rcases mul_eq_zero.1 h1 with h | h
    · rw [h] at h0; simp at h0; exact absurd h0 (hu' R hR)
    · exact h
  obtain ⟨F, hF, a, ha, hFR⟩ := Manifold.mem_ridges.1 hR
  obtain ⟨G, ⟨hG, hGF, hsub⟩, huniq⟩ := M.other F hF a ha
  obtain ⟨b, hbG, hb, hGb⟩ := M.other_eq hF hG ha hsub
  rw [hFR] at hb hGb hsub
  have haR : a ∉ R := hFR ▸ notMem_erase a F
  have hFa : F = insert a R := by rw [← hFR, insert_erase ha]
  have hRF : R ⊆ F := hFR ▸ erase_subset a F
  have hRG : G.erase b = R := by rw [hGb, erase_insert hb]
  -- only `F` and `G` have the ridge `R`
  have only : ∀ H ∈ M.facets, H ≠ F → H ≠ G → ∀ i ∈ H, H.erase i ≠ R := by
    intro H hH h1 h2 i _ h
    exact h2 (huniq H ⟨hH, h1, by rw [hFR, ← h]; exact erase_subset _ _⟩)
  set rest := (M.facets.erase F).erase G with hrest
  have split : ∀ v, degree y M v
      = (if (∀ i ∈ F, 0 < lam y F v i) then chi y M F else 0)
        + (if (∀ i ∈ G, 0 < lam y G v i) then chi y M G else 0)
        + ∑ H ∈ rest, if (∀ i ∈ H, 0 < lam y H v i) then chi y M H else 0 := by
    intro v
    rw [degree_eq_sum_ite, ← add_sum_erase _ _ hF,
      ← add_sum_erase _ _ (mem_erase.2 ⟨hGF, hG⟩), add_assoc]
  have hrest_ev : ∀ᶠ t in 𝓝 τ, ∀ H ∈ rest,
      ((∀ i ∈ H, 0 < lam y H (p t) i) ↔ (∀ i ∈ H, 0 < lam y H (p τ) i)) := by
    rw [eventually_all_finset]
    intro H hH
    simp only [hrest, mem_erase] at hH
    refine stable H hH.2.2 fun i hi => key H hH.2.2 i hi (other_ne _ ?_ ?_)
    · exact Manifold.mem_ridges.2 ⟨H, hH.2.2, i, hi, rfl⟩
    · exact only H hH.2.2 hH.2.1 hH.1 i hi
  -- on the ridge, the coordinates in `F` and in `G` agree
  have hFa0 : lam y F (p τ) a = 0 := by
    have := ridgeDet_eq_lam hy hRc haR (p τ)
    rw [h0, ← hFa] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (ridgeDet_ne_zero hy hRc haR)
  have hsum : ∑ i ∈ R, lam y F (p τ) i • y i = p τ := by
    conv_rhs => rw [← sum_lam hy (M.card_facet F hF) (p τ)]
    rw [hFa, sum_insert haR, ← hFa, hFa0, zero_smul, zero_add]
  have hGR : ∀ i ∈ R, lam y G (p τ) i = lam y F (p τ) i := by
    intro i hi
    refine lam_unique hy (M.card_facet G hG)
      (c := fun j => if j = b then 0 else lam y F (p τ) j) ?_ (hsub hi) |>.trans ?_
    · rw [hGb, sum_insert hb, if_pos rfl, zero_smul, zero_add]
      conv_rhs => rw [← hsum]
      exact sum_congr rfl fun j hj => by rw [if_neg]; rintro rfl; exact hb hj
    · rw [if_neg]; rintro rfl; exact hb hi
  have hFRne : ∀ i ∈ R, lam y F (p τ) i ≠ 0 := by
    intro i hi
    refine key F hF i (hRF hi) (other_ne _ ?_ ?_)
    · exact Manifold.mem_ridges.2 ⟨F, hF, i, hRF hi, rfl⟩
    · intro h; exact notMem_erase i F (h ▸ hi)
  have hR_ev : ∀ᶠ t in 𝓝 τ, ∀ i ∈ R,
      (0 < lam y F (p t) i ↔ 0 < lam y F (p τ) i) ∧
      (0 < lam y G (p t) i ↔ 0 < lam y F (p τ) i) := by
    rw [eventually_all_finset]
    intro i hi
    refine (eventually_pos_iff (continuousAt_lam hy (M.card_facet F hF) u w i τ)
      (hFRne i hi)).and ?_
    have := eventually_pos_iff (continuousAt_lam hy (M.card_facet G hG) u w i τ)
      (show lam y G (p τ) i ≠ 0 by rw [hGR i hi]; exact hFRne i hi)
    filter_upwards [this] with t ht
    rw [← hGR i hi]; exact ht
  have hD : ∀ᶠ t in 𝓝[≠] τ, ridgeDet y R (p t) ≠ 0 := by
    have : ∀ t, t ≠ τ → ridgeDet y R (p t) ≠ 0 := by
      intro t ht h
      rw [hL] at h h0
      have : (t - τ) * (ridgeDet y R w - ridgeDet y R u) = 0 := by
        linear_combination h - h0
      rcases mul_eq_zero.1 this with h' | h'
      · exact ht (sub_eq_zero.1 h')
      · have e : ridgeDet y R w = ridgeDet y R u := sub_eq_zero.1 h'
        rw [e] at h0
        exact hu' R hR (by linear_combination h0)
    exact eventually_mem_nhdsWithin.mono this
  -- the sign of each coordinate off the ridge
  set τa : ℝ := (SignType.sign (ridgeDet y R (y a)) : ℝ) with hτa
  set τb : ℝ := (SignType.sign (ridgeDet y R (y b)) : ℝ) with hτb
  have off : ∀ (c : Fin V), c ∉ R → ∀ v, (0 < lam y (insert c R) v c ↔
      0 < (SignType.sign (ridgeDet y R (y c)) : ℝ) * ridgeDet y R v) := by
    intro c hc v
    have hne := ridgeDet_ne_zero hy hRc hc
    rw [ridgeDet_eq_lam hy hRc hc v]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [sign_neg h, SignType.coe_neg_one, neg_one_mul]
      rw [← mul_neg]
      exact (mul_pos_iff_of_pos_right (neg_pos.2 h)).symm
    · simp only [sign_pos h, SignType.coe_one, one_mul]
      exact (mul_pos_iff_of_pos_right h).symm
  -- coherence of the two orientations
  have hcoh : M.eps G * (-1) ^ pos R b = -(M.eps F * (-1) ^ pos R a) := by
    have := M.coherent F hF G hG a ha b hbG hGF.symm (by rw [hFR, hRG])
    rw [hFR, hRG] at this
    linear_combination this
  set s : ℝ := M.eps F * (-1) ^ pos R a * (-1) ^ m with hs
  have chiF : chi y M F = s * τa := by
    rw [hFa, chi_insert M hRc haR, ← hFa, hs, hτa]; ring
  have chiG : chi y M G = (-s) * τb := by
    rw [hGb, chi_insert M hRc hb, ← hGb, hcoh, hs, hτb]; ring
  have pos_iff : ∀ (H : Finset (Fin V)) (c : Fin V), c ∉ R → H = insert c R → ∀ t,
      (∀ i ∈ R, (0 < lam y H (p t) i ↔ 0 < lam y F (p τ) i)) →
      ((∀ i ∈ H, 0 < lam y H (p t) i) ↔
        (0 < (SignType.sign (ridgeDet y R (y c)) : ℝ) * ridgeDet y R (p t)) ∧
        ∀ i ∈ R, 0 < lam y F (p τ) i) := by
    intro H c hc hH t h
    subst hH
    rw [forall_mem_insert, off c hc]
    exact and_congr_right' (forall₂_congr h)
  refine ⟨(if ∀ i ∈ R, 0 < lam y F (p τ) i then s * (τa - τb) / 2 else 0)
      + ∑ H ∈ rest, (if (∀ i ∈ H, 0 < lam y H (p τ) i) then chi y M H else 0), ?_⟩
  filter_upwards [hD, eventually_nhdsWithin_of_eventually_nhds hR_ev,
    eventually_nhdsWithin_of_eventually_nhds hrest_ev] with t htD htR htrest
  show degree y M (p t) = _
  rw [split]
  congr 1
  swap
  · exact sum_congr rfl fun H hH => if_congr (htrest H hH) rfl rfl
  have eF := pos_iff F a haR hFa t fun i hi => (htR i hi).1
  have eG := pos_iff G b hb hGb t fun i hi => (htR i hi).2
  rw [if_congr eF rfl rfl, if_congr eG rfl rfl, chiF, chiG]
  by_cases hall : ∀ i ∈ R, 0 < lam y F (p τ) i
  · rw [if_congr (and_iff_left hall) rfl rfl, if_congr (and_iff_left hall) rfl rfl, if_pos hall]
    exact two_terms (sign_unit (ridgeDet_ne_zero hy hRc haR))
      (sign_unit (ridgeDet_ne_zero hy hRc hb)) htD
  · rw [if_neg (fun h => hall h.2), if_neg (fun h => hall h.2), if_neg hall, add_zero]

/-- Degree invariance along a segment whose walls are crossed one at a time. -/
lemma degree_segment (hy : GenPos y) (M : Manifold m V)
    {u w : Fin (m + 1) → ℝ} (hu : Generic y M u) (hw : Generic y M w)
    (hsep : ∀ R ∈ M.ridges, ∀ R' ∈ M.ridges, R ≠ R' →
      ridgeDet y R u * ridgeDet y R' w - ridgeDet y R' u * ridgeDet y R w ≠ 0) :
    degree y M u = degree y M w := by
  set g : ℝ → ℝ := fun t => degree y M ((1 - t) • u + t • w) with hg
  have h := degree_eventually_const hy M hu hsep
  choose c hc using h
  have locconst : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro τ
    have h1 : ∀ᶠ t in 𝓝 τ, t ≠ τ → g t = c τ := eventually_nhdsWithin_iff.1 (hc τ)
    filter_upwards [h1.eventually_nhds] with t ht
    by_cases e : t = τ
    · rw [e]
    have h2 : ∀ᶠ s in 𝓝 t, g s = c τ := by
      filter_upwards [ht, isOpen_ne.mem_nhds e] with s hs hs' using hs hs'
    obtain ⟨s, hs1, hs2⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds h2).and (hc t)).exists
    exact hs2.symm.trans hs1
  -- at the two generic end points the value is the degree there
  have endpt : ∀ τ : ℝ, Generic y M ((1 - τ) • u + τ • w) → c τ = g τ := by
    intro τ hτ
    have : ∀ᶠ t in 𝓝 τ, g t = g τ := by
      have : ∀ᶠ t in 𝓝 τ, ∀ F ∈ M.facets,
          ((∀ i ∈ F, 0 < lam y F ((1 - t) • u + t • w) i) ↔
            (∀ i ∈ F, 0 < lam y F ((1 - τ) • u + τ • w) i)) := by
        rw [eventually_all_finset]
        intro F hF
        have : ∀ᶠ t in 𝓝 τ, ∀ i ∈ F, (0 < lam y F ((1 - t) • u + t • w) i ↔
            0 < lam y F ((1 - τ) • u + τ • w) i) := by
          rw [eventually_all_finset]
          intro i hi
          exact eventually_pos_iff (continuousAt_lam hy (M.card_facet F hF) u w i τ)
            (hτ F hF i hi)
        filter_upwards [this] with t ht
        exact forall₂_congr ht
      filter_upwards [this] with t ht
      show degree y M _ = degree y M _
      rw [degree_eq_sum_ite, degree_eq_sum_ite]
      exact sum_congr rfl fun F hF => if_congr (ht F hF) rfl rfl
    obtain ⟨s, hs1, hs2⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (s := {τ}ᶜ) this).and (hc τ)).exists
    exact hs2.symm.trans hs1
  have := locconst.apply_eq_of_preconnectedSpace 0 1
  rw [endpt 0 (by simpa using hu), endpt 1 (by simpa using hw)] at this
  simpa [hg] using this

/-- **The degree does not depend on the generic direction.** -/
theorem degree_indep (hy : GenPos y) (M : Manifold m V) {u u' : Fin (m + 1) → ℝ}
    (hu : Generic y M u) (hu' : Generic y M u') :
    degree y M u = degree y M u' := by
  rcases M.facets.eq_empty_or_nonempty with h | ⟨F, hF⟩
  · simp [degree, h]
  have hV : m < V := by
    have := card_le_univ F
    rw [M.card_facet F hF, Fintype.card_fin] at this
    omega
  have gu := (generic_iff hy M u).1 hu
  have gu' := (generic_iff hy M u').1 hu'
  -- an intermediate direction `w` in general position with respect to both
  let pairs := (M.ridges ×ˢ M.ridges).filter fun q => q.1 ≠ q.2
  let fam : (Finset (Fin V) ⊕ (Finset (Fin V) × Finset (Fin V))
      ⊕ (Finset (Fin V) × Finset (Fin V))) → ((Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun R => ridgeDet y R) (Sum.elim
      (fun q => ridgeDet y q.1 u • ridgeDet y q.2 - ridgeDet y q.2 u • ridgeDet y q.1)
      (fun q => ridgeDet y q.1 u' • ridgeDet y q.2 - ridgeDet y q.2 u' • ridgeDet y q.1))
  obtain ⟨w, hw⟩ := exists_forall_ne_zero (M.ridges.disjSum (pairs.disjSum pairs)) fam (by
    rintro (R | q | q) h
    · exact ridgeDet_ne_zero_map hy (Manifold.card_ridge (inl_mem_disjSum.1 h)) hV
    · have h := inl_mem_disjSum.1 (inr_mem_disjSum.1 h)
      simp only [pairs, mem_filter, mem_product] at h
      exact sep_ne_zero hy (Manifold.card_ridge h.1.1) (Manifold.card_ridge h.1.2) h.2
        (gu _ h.1.2)
    · have h := inr_mem_disjSum.1 (inr_mem_disjSum.1 h)
      simp only [pairs, mem_filter, mem_product] at h
      exact sep_ne_zero hy (Manifold.card_ridge h.1.1) (Manifold.card_ridge h.1.2) h.2
        (gu' _ h.1.2))
  have gw : Generic y M w := (generic_iff hy M w).2 fun R hR =>
    hw (.inl R) (inl_mem_disjSum.2 hR)
  have h1 : degree y M u = degree y M w := by
    refine degree_segment hy M hu gw fun R hR R' hR' hne => ?_
    have := hw (.inr (.inl (R, R'))) (inr_mem_disjSum.2 (inl_mem_disjSum.2
      (mem_filter.2 ⟨mem_product.2 ⟨hR, hR'⟩, hne⟩)))
    simpa [fam] using this
  have h2 : degree y M u' = degree y M w := by
    refine degree_segment hy M hu' gw fun R hR R' hR' hne => ?_
    have := hw (.inr (.inr (R, R'))) (inr_mem_disjSum.2 (inr_mem_disjSum.2
      (mem_filter.2 ⟨mem_product.2 ⟨hR, hR'⟩, hne⟩)))
    simpa [fam] using this
  rw [h1, h2]

end DegreeBound
