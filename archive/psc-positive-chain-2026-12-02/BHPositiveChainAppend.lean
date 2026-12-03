/-! Source-pinned candidate for insertion before the namespace end of
BHNineDeficitSelection.lean (blob d81d925dbc89b2c291d7572b29a57cbace6e20b4).
Not kernel-checked. No new axioms, sorry or admit. -/

/-- A positive j-window condition forces a positive gap of every complementary
short length. This is the untilted rotation on -S, not reverse tilted rotation. -/
theorem positive_complementary_gap {R : List Rank} {s j g : ℕ}
    (hR : Standing R s) (hj : 1 ≤ j) (hjL : j ≤ R.length)
    (hg : 1 ≤ g) (hgM : g ≤ R.length - j + 1)
    (hpos : ∀ v, v + j ≤ R.length → 1 ≤ gapNet R v j) :
    ∃ v, v + g ≤ R.length ∧ 1 ≤ gapNet R v g := by
  by_contra hno
  push Not at hno
  have hgap : ∀ v, v + g ≤ R.length → net R (v + g) ≤ net R v := by
    intro v hv
    have h := hno v hv
    unfold gapNet at h
    omega
  by_cases hg1 : g = 1
  · subst g
    have h : ∀ k ≤ R.length, net R k ≤ 0 := by
      intro k
      induction k with
      | zero => simp [net_zero]
      | succ k ih =>
        intro hk
        have hstep := hgap k (by omega)
        exact hstep.trans (ih (by omega))
    have hh := h R.length le_rfl
    rw [hR.net] at hh
    omega
  · have hstart := hpos 0 (by omega)
    simp only [gapNet, Nat.zero_add, net_zero, sub_zero] at hstart
    refine no_two_window_walk (fun x => -net R x) j g R.length
      (R.length - j) (-1) 0 (by omega) hj (by omega) (by norm_num)
      ?_ ?_ ?_ ?_ ?_
    · simp [net_zero]
    · omega
    · intro z hz₁ hz₂
      omega
    · intro x hx
      have h := hpos x (by omega)
      unfold gapNet at h
      rw [Nat.add_comm j x]
      omega
    · intro x hx
      have h := hgap x hx
      omega

private lemma chain_gap_bounds {R : List Rank} {s v g : ℕ}
    (hR : Standing R s) (hv : v + g ≤ R.length) :
    -9 ≤ gapNet R v g ∧ gapNet R v g ≤ 11 := by
  have h₁ := window_lower R (show 0 ≤ v by omega)
  have h₂ := window_lower R (show v ≤ v + g by omega)
  have h₃ := window_lower R hv
  have hd₁ := deficit_bounds hR (show v ≤ v + g by omega)
  have hd₂ := deficit_bounds hR hv
  simp only [pre_zero, net_zero] at h₁
  unfold gapNet
  have ht := hR.net
  have hd := hR.deficits
  omega

/-- The least return-window net is at most six, including overlapping windows. -/
theorem positive_return_net_le_six {R : List Rank} {s j : ℕ}
    (hR : Standing R s) (hj : j ≤ R.length) {m : ℤ}
    (hgap : ∀ v, v + j ≤ R.length → m ≤ gapNet R v j) : m ≤ 6 := by
  have hh : R.length - j + j = R.length := by omega
  have h₁ := hgap 0 (by omega)
  have h₂ := hgap (R.length - j) (by omega)
  simp only [gapNet, Nat.zero_add, net_zero, sub_zero] at h₁
  simp only [gapNet, hh, hR.net] at h₂
  by_cases hfit : 2 * j ≤ R.length
  · have hmid := window_lower R (show j ≤ R.length - j by omega)
    have hd := deficit_bounds hR (show j ≤ R.length - j by omega)
    omega
  · have hl := window_lower R (show 0 ≤ R.length - j by omega)
    have hr := window_lower R (show j ≤ R.length by omega)
    have hd := deficit_bounds hR (show R.length - j ≤ j by omega)
    have htot := hR.deficits
    rw [pre_zero, net_zero] at hl
    rw [hR.net] at hr
    omega

/-- Positive minimum return net keeps the upward Q entry within L+1. -/
theorem positive_return_entry_upper {R : List Rank} {t : ℕ}
    (hR : Standing R t) {m a : ℤ} (ha : 0 ≤ a)
    (hgap : ∀ v, v + (t - 1) ≤ R.length → m ≤ gapNet R v (t - 1)) :
    (t : ℤ) - 2 - a + m ≤ R.length + 1 := by
  have h := hgap 0 (by have := hR.length; omega)
  simp only [gapNet, Nat.zero_add, net_zero, sub_zero] at h
  have hl := net_lower R (show t - 1 ≤ R.length by have := hR.length; omega)
  have ht := hR.counter
  rw [hR.net] at hl
  omega

/-- Safe lower bound after ruling out immediate T drains. -/
theorem positive_safe_return_lower {R : List Rank} {t v : ℕ}
    (hR : Standing R t) {a : ℤ} (hv : v + (t - 1) ≤ R.length)
    (hno : ∀ x, x + t ≤ R.length → a + 1 ≤ gapNet R x t) :
    a - 10 ≤ gapNet R v (t - 1) := by
  have ht := hR.counter
  have hL := hR.length
  by_cases hr : v + t ≤ R.length
  · have hfull := hno v hr
    have hlast := (chain_gap_bounds hR (v := v + (t - 1)) (g := 1) (by omega)).2
    have heq : v + (t - 1) + 1 = v + t := by omega
    simp only [gapNet, heq] at hlast
    unfold gapNet at hfull ⊢
    omega
  · have hl : v - 1 + t ≤ R.length := by omega
    have hfull := hno (v - 1) hl
    have hfirst := (chain_gap_bounds hR (v := v - 1) (g := 1) (by omega)).2
    have heq : v - 1 + 1 = v := by omega
    have heq' : v - 1 + t = v + (t - 1) := by omega
    simp only [gapNet, heq] at hfirst
    simp only [gapNet, heq'] at hfull
    unfold gapNet
    omega

/-- Signed packet definitions. The Boolean changes the original-track offset,
not the order of the source occurrences. -/
def chainT (R : List Rank) (a t : ℤ) : Bool → OverlapCoordinates Letter
  | false => packet (2 + a) (R.length + 2 + t) (-1)
  | true => packet (-(2 + a)) (-(R.length + 2 + t)) 1

def chainQ (R : List Rank) (a t : ℤ) : Bool → OverlapCoordinates Letter
  | false => packet (-(2 + a)) (-(R.length + 2 + t)) 2
  | true => packet (2 + a) (R.length + 2 + t) (-2)

/-- Direct T-to-T drain, actual ordered cuts. -/
theorem chain_drain_cut {R : List Rank} {s v g : ℕ} (hR : Standing R s)
    (hv : v + g ≤ R.length) (a : ℤ) (flip : Bool) :
    LiteralOverlapChild (substitution R) (chainT R a g flip)
      (chainT R (gapMarks R v g) ((g : ℤ) - 1 - a + gapNet R v g) (!flip)) := by
  cases flip
  · simp only [chainT, Bool.not_false, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v + g) (k := v) hv (by omega) <;> push_cast <;> omega
  · simp only [chainT, Bool.not_true, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v) (k := v + g) (by omega) hv <;> push_cast <;> omega

/-- Entry to Q from a T return gap of length g. -/
theorem chain_return_cut {R : List Rank} {s v g : ℕ} (hR : Standing R s)
    (hv : v + g ≤ R.length) (a : ℤ) (flip : Bool) :
    LiteralOverlapChild (substitution R) (chainT R a ((g : ℤ) + 1) flip)
      (chainQ R (gapMarks R v g) ((g : ℤ) - 1 - a + gapNet R v g) flip) := by
  cases flip
  · simp only [chainT, chainQ, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v + g) (k := v) hv (by omega) <;> push_cast <;> omega
  · simp only [chainT, chainQ, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v) (k := v + g) (by omega) hv <;> push_cast <;> omega

/-- Q-to-Q positive complementary cut: the retained gap has length L+2-q.
The result has counter q-a-w and excess 2-p. -/
theorem chain_qq_cut {R : List Rank} {s v g q : ℕ} (hR : Standing R s)
    (hv : v + g ≤ R.length) (hqg : q + g = R.length + 2)
    (a : ℤ) (flip : Bool) :
    LiteralOverlapChild (substitution R) (chainQ R a q flip)
      (chainQ R (2 - gapMarks R v g) ((q : ℤ) - a - gapNet R v g) (!flip)) := by
  cases flip
  · simp only [chainQ, Bool.not_false, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v + g) (k := v) hv (by omega) <;> push_cast <;> omega
  · simp only [chainQ, Bool.not_true, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v) (k := v + g) (by omega) hv <;> push_cast <;> omega

/-- Q-to-T positive complementary cut, including zero-length gap at q=L+1. -/
theorem chain_qt_cut {R : List Rank} {s v g q : ℕ} (hR : Standing R s)
    (hv : v + g ≤ R.length) (hqg : q + g = R.length + 1)
    (a : ℤ) (flip : Bool) :
    LiteralOverlapChild (substitution R) (chainQ R a q flip)
      (chainT R (2 - gapMarks R v g) ((q : ℤ) + 1 - a - gapNet R v g) flip) := by
  cases flip
  · simp only [chainQ, chainT, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v + g) (k := v) hv (by omega) <;> push_cast <;> omega
  · simp only [chainQ, chainT, gapMarks, gapNet]
    rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
    apply literal_cut hR (i := v) (k := v + g) (by omega) hv <;> push_cast <;> omega

/-- Family flag: false T, true Q. -/
def chainPacket (R : List Rank) (f : Bool) (a t : ℤ) (flip : Bool) : OverlapCoordinates Letter :=
  if f then chainQ R a t flip else chainT R a t flip

/-- All Q counters at or above the original T counter admit a positive-window
chain down to a strictly smaller counter. Only the final q=t,a=2 case uses a
Q-to-T cut; this avoids the lower-bound failure at t=12,w=11. -/
theorem positive_q_chain {R : List Rank} {t : ℕ} (hR : Standing R t)
    (hpos : ∀ v, v + (t - 1) ≤ R.length → 1 ≤ gapNet R v (t - 1)) :
    ∀ q : ℕ, t ≤ q → q ≤ R.length + 1 → ∀ b : ℤ, 0 ≤ b → b ≤ 2 → ∀ flip : Bool,
      ∃ (f : Bool) (c : ℤ) (u : ℕ) (sg : Bool),
        0 ≤ c ∧ c ≤ 2 ∧ u < t ∧
        Relation.ReflTransGen (LiteralOverlapChild (substitution R))
          (chainQ R b q flip) (chainPacket R f c u sg) := by
  have ht := hR.counter
  have hL := hR.length
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro htq hqL b hb₀ hb₂ flip
    by_cases hfinal : q = t ∧ b = 2
    · obtain ⟨rfl, rfl⟩ := hfinal
      let g := R.length + 1 - t
      have hg : 1 ≤ g := by dsimp [g]; omega
      have hgM : g ≤ R.length - (t - 1) + 1 := by dsimp [g]; omega
      obtain ⟨v, hv, hw⟩ := positive_complementary_gap hR
        (j := t - 1) (g := g) (by omega) (by omega) hg hgM hpos
      have hwu := (chain_gap_bounds hR hv).2
      have hm := marks_bounds hR (show v ≤ v + g by omega)
      let u : ℕ := ((t : ℤ) + 1 - 2 - gapNet R v g).toNat
      have hu : (u : ℤ) = (t : ℤ) + 1 - 2 - gapNet R v g := by
        dsimp [u]
        exact Int.toNat_of_nonneg (by omega)
      have hcut := chain_qt_cut hR hv (q := t) (by dsimp [g]; omega) 2 flip
      rw [← hu] at hcut
      refine ⟨false, 2 - gapMarks R v g, u, flip, ?_, ?_, by omega, ?_⟩
      · unfold gapMarks; omega
      · unfold gapMarks; omega
      · simpa [chainPacket] using Relation.ReflTransGen.single hcut
    · let g := R.length + 2 - q
      have hg : 1 ≤ g := by dsimp [g]; omega
      have hgM : g ≤ R.length - (t - 1) + 1 := by dsimp [g]; omega
      obtain ⟨v, hv, hw⟩ := positive_complementary_gap hR
        (j := t - 1) (g := g) (by omega) (by omega) hg hgM hpos
      have hwu := (chain_gap_bounds hR hv).2
      have hm := marks_bounds hR (show v ≤ v + g by omega)
      let u : ℕ := ((q : ℤ) - b - gapNet R v g).toNat
      -- b is an integer, so the exceptional branch is the only possible underflow.
      have hu : (u : ℤ) = (q : ℤ) - b - gapNet R v g := by
        dsimp [u]
        exact Int.toNat_of_nonneg (by omega)
      have huq : u < q := by omega
      have hc₀ : 0 ≤ 2 - gapMarks R v g := by unfold gapMarks; omega
      have hc₂ : 2 - gapMarks R v g ≤ 2 := by unfold gapMarks; omega
      have hcut := chain_qq_cut hR hv (q := q) (by dsimp [g]; omega) b flip
      rw [← hu] at hcut
      by_cases hut : u < t
      · exact ⟨true, _, u, !flip, hc₀, hc₂, hut,
          by simpa [chainPacket] using Relation.ReflTransGen.single hcut⟩
      · obtain ⟨f, c, z, sg, hc, hc', hz, hp⟩ := ih u huq (by omega) (by omega)
          (2 - gapMarks R v g) hc₀ hc₂ (!flip)
        exact ⟨f, c, z, sg, hc, hc', hz, (Relation.ReflTransGen.single hcut).trans hp⟩

/-- Unconditional high T literal descent for counters 12..L. The endpoint
counter is strictly smaller, not merely a lower rank. -/
theorem exists_high_t_literal_descent {R : List Rank} {t : ℕ} (hR : Standing R t)
    {a : ℤ} (ha₀ : 0 ≤ a) (ha₂ : a ≤ 2) (flip : Bool) :
    ∃ (f : Bool) (c : ℤ) (u : ℕ) (sg : Bool),
      0 ≤ c ∧ c ≤ 2 ∧ u < t ∧
      Relation.ReflTransGen (LiteralOverlapChild (substitution R))
        (chainT R a t flip) (chainPacket R f c u sg) := by
  have ht := hR.counter
  have hL := hR.length
  by_cases hdrain : ∃ v, v + t ≤ R.length ∧ gapNet R v t ≤ a
  · obtain ⟨v, hv, hw⟩ := hdrain
    have hwl := (chain_gap_bounds hR hv).1
    have hm := marks_bounds hR (show v ≤ v + t by omega)
    let u : ℕ := ((t : ℤ) - 1 - a + gapNet R v t).toNat
    have hu : (u : ℤ) = (t : ℤ) - 1 - a + gapNet R v t := by
      dsimp [u]
      exact Int.toNat_of_nonneg (by omega)
    have hcut := chain_drain_cut hR hv a flip
    rw [← hu] at hcut
    refine ⟨false, gapMarks R v t, u, !flip, ?_, ?_, by omega, ?_⟩
    · unfold gapMarks; omega
    · unfold gapMarks; omega
    · simpa [chainPacket] using Relation.ReflTransGen.single hcut
  · have hno : ∀ v, v + t ≤ R.length → a + 1 ≤ gapNet R v t := by
      intro v hv
      by_contra h
      exact hdrain ⟨v, hv, by omega⟩
    let j := t - 1
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (Finset.range (R.length - j + 1))
      (fun v => gapNet R v j) ⟨0, by simp⟩
    have hv' : v + j ≤ R.length := by simp at hv; omega
    let m := gapNet R v j
    have hleast : ∀ x, x + j ≤ R.length → m ≤ gapNet R x j := by
      intro x hx
      exact hmin x (by simp; omega)
    have hml := positive_safe_return_lower hR (v := v) hv' hno
    have hmu := positive_return_entry_upper hR ha₀ hleast
    have hm := marks_bounds hR (show v ≤ v + j by omega)
    let b := gapMarks R v j
    have hb₀ : 0 ≤ b := by dsimp [b, gapMarks]; omega
    have hb₂ : b ≤ 2 := by dsimp [b, gapMarks]; omega
    let q : ℕ := ((t : ℤ) - 2 - a + m).toNat
    have hq : (q : ℤ) = (t : ℤ) - 2 - a + m := by
      dsimp [q]
      exact Int.toNat_of_nonneg (by dsimp [m, j] at *; omega)
    have hcut := chain_return_cut hR hv' a flip
    have hjc : (j : ℤ) + 1 = (t : ℤ) := by dsimp [j]; omega
    have hqc : (j : ℤ) - 1 - a + gapNet R v j = (q : ℤ) := by dsimp [m] at hq; omega
    rw [hjc, hqc] at hcut
    change LiteralOverlapChild (substitution R) (chainT R a t flip) (chainQ R b q flip) at hcut
    by_cases hqt : q < t
    · exact ⟨true, b, q, flip, hb₀, hb₂, hqt,
        by simpa [chainPacket] using Relation.ReflTransGen.single hcut⟩
    · have hpos : ∀ x, x + (t - 1) ≤ R.length → 1 ≤ gapNet R x (t - 1) := by
        intro x hx
        have h := hleast x hx
        omega
      obtain ⟨f, c, u, sg, hc₀, hc₂, hu, hp⟩ := positive_q_chain hR hpos q
        (by omega) (by omega) b hb₀ hb₂ flip
      exact ⟨f, c, u, sg, hc₀, hc₂, hu, (Relation.ReflTransGen.single hcut).trans hp⟩

/-- Both signs of a valid signed chart are strict for the source companion
lengths. Negating the displacement exchanges the two strict inequalities. -/
private lemma chain_packet_interior {R : List Rank} {β : ℝ}
    (hβ : (R.length + 2 : ℝ) < β) (h13 : (13 : ℝ) ≤ R.length + 2)
    (hcubic : β ^ 3 = (R.length + 1) * β ^ 2 + (R.length + 3) * β + 2)
    {a t : ℤ} (ha : 0 ≤ a ∧ a ≤ 2) (ht : 0 ≤ t ∧ t ≤ R.length + 1)
    (f flip : Bool) : (chainPacket R f a t flip).Interior (companionLength β) := by
  have hx : 2 ≤ 2 + a ∧ 2 + a ≤ 4 := by omega
  have hT := tPacket_interior hβ h13 hx ht
  have hQ := qPacket_interior hβ h13 hcubic hx ht
  cases f <;> cases flip
  · simpa [chainPacket, chainT, tPacket] using hT
  · simp only [OverlapCoordinates.Interior, tPacket, packet, length_packet, length_C] at hT
    simp [chainPacket, chainT, OverlapCoordinates.Interior, packet, length_packet, length_C]
    push_cast at hT ⊢
    constructor <;> linarith [hT.1, hT.2]
  · simpa [chainPacket, chainQ, qPacket] using hQ
  · simp only [OverlapCoordinates.Interior, qPacket, packet, length_packet, length_C] at hQ
    simp [chainPacket, chainQ, OverlapCoordinates.Interior, packet, length_packet, length_C]
    push_cast at hQ ⊢
    constructor <;> linarith [hQ.1, hQ.2]

/-- Strict original-track reachability and endpoint rank descent for every high
T chart with 12<=t<=L. No centre-size hypothesis. -/
theorem exists_high_t_strict_descent {R : List Rank} {t : ℕ} (hR : Standing R t)
    {a : ℤ} (ha₀ : 0 ≤ a) (ha₂ : a ≤ 2) (flip : Bool) :
    ∃ (f : Bool) (c : ℤ) (u : ℕ) (sg : Bool),
      0 ≤ c ∧ c ≤ 2 ∧ u < t ∧
      (10 * (u : ℤ) + (if f then 5 else 0) + 4 - c < 10 * (t : ℤ) + 4 - a) ∧
      ∃ β : ℝ, 1 < β ∧ LengthData (substitution R) (companionLength β) β ∧
        ∃ (hu : (chainT R a t flip).Interior (companionLength β))
          (hv : (chainPacket R f c u sg).Interior (companionLength β)),
          OverlapReach (substitution R) (companionLength β)
            ⟨chainT R a t flip, hu⟩ ⟨chainPacket R f c u sg, hv⟩ := by
  obtain ⟨f, c, u, sg, hc₀, hc₂, hut, hp⟩ := exists_high_t_literal_descent hR ha₀ ha₂ flip
  obtain ⟨β, hβ, hcubic, hL⟩ := exists_lengths hR
  have ht := hR.counter
  have hlen := hR.length
  have h13 : (13 : ℝ) ≤ R.length + 2 := by
    have : (13 : ℕ) ≤ R.length + 2 := by omega
    exact_mod_cast this
  have hbound : (0 : ℤ) ≤ u ∧ (u : ℤ) ≤ R.length + 1 := by omega
  have hv := chain_packet_interior hβ h13 hcubic ⟨hc₀, hc₂⟩ hbound f sg
  obtain ⟨hu, hreach⟩ := overlap_reach_of_literal_path hL hp hv
  refine ⟨f, c, u, sg, hc₀, hc₂, hut, ?_, β, by linarith, hL, hu, hv, hreach⟩
  cases f <;> simp <;> omega
