import PscVerif.BetaFamilyFixedWord

/-!
# Balanced-pair certificates for the fixed word of `σ_k²`

Kebis–Luca–Ouaknine–Scoones–Worrell (arXiv:2405.05279, Lemma 8) show that a
fixed point `u` of a primitive morphism `φ` is eventually periodic or *echoing*
as soon as there is a finite set `Γ` of balanced pairs such that `φ` lifts to `Γ`
and the lifted morphism satisfies the coincidence condition. Their balanced-pair
algorithm starts from the irreducible factors of `(xy, yx)`, where `x` is a
non-empty prefix of `u` and `xyx` is a prefix of `u`.

This module supplies the finite combinatorics in checkable form, for
`φ = σ_k²` on letters encoded as `0, 1, 2`:

* `split p` factors a balanced pair at every balanced prefix, giving balanced
  pieces (`split_bal`) that concatenate back to `p` (`split_flatten`);
* `children k p = split (φ p₁, φ p₂)`, so a set closed under `children` is one to
  which `φ` lifts;
* `closedB`, `rankB`, `depthB` are Boolean checkers. Their soundness lemmas give
  closure, the coincidence condition (`Reach`) and generation from the seed
  (`Gen`), so a certificate is checked by kernel evaluation;
* `img_val`, `pref_val` bind the encoded morphism to the literal substitution
  `Psc.ParameterFamilyRows.substitution k` and its fixed word.

The certificates themselves are in `PscVerif.BetaFamilyBalancedPairsData`.
Lemma 8, echoing and the transcendence theorem built on it are external and not
formalized. Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyBalancedPairs

open Psc.Binomial (subst)
open Psc.ParameterFamilyRows (substitution)

abbrev W := List Nat

/-- `σ_k` on encoded letters. -/
def s1 (k : Nat) : Nat → W
  | 0 => [1]
  | 1 => [0] ++ List.replicate k 1 ++ [2]
  | _ => [0, 0, 1]

/-- `σ_k²` on encoded letters. -/
def sq (k : Nat) (a : Nat) : W := ((s1 k a).map (s1 k)).flatten

/-- `σ_k²` on encoded words. -/
def img (k : Nat) (w : W) : W := (w.map (sq k)).flatten

/-- Equal letter counts. -/
def bal (u v : W) : Bool :=
  u.count 0 == v.count 0 && u.count 1 == v.count 1 && u.count 2 == v.count 2

def splitAux : Nat → W → W → W → W → List (W × W)
  | 0, _, _, _, _ => []
  | n + 1, u, v, accu, accv =>
    match u, v with
    | a :: u', b :: v' =>
      if bal (accu ++ [a]) (accv ++ [b]) then (accu ++ [a], accv ++ [b]) :: splitAux n u' v' [] []
      else splitAux n u' v' (accu ++ [a]) (accv ++ [b])
    | _, _ => []

/-- The contribution of one aligned letter pair to the count difference. -/
def dlt (a b i : Nat) : Int := (if a = i then 1 else 0) - (if b = i then 1 else 0)

/-- Linear-time splitting: carry the three count differences and reversed
accumulators. `splitGo_eq` proves it equal to the specification `splitAux`. -/
def splitGo : W → W → Int → Int → Int → W → W → List (W × W)
  | a :: u, b :: v, d0, d1, d2, ru, rv =>
    if d0 + dlt a b 0 = 0 ∧ d1 + dlt a b 1 = 0 ∧ d2 + dlt a b 2 = 0 then
      ((a :: ru).reverse, (b :: rv).reverse) :: splitGo u v 0 0 0 [] []
    else splitGo u v (d0 + dlt a b 0) (d1 + dlt a b 1) (d2 + dlt a b 2) (a :: ru) (b :: rv)
  | _, _, _, _, _, _, _ => []

/-- Factor a balanced pair at every balanced prefix. -/
def split (p : W × W) : List (W × W) := splitGo p.1 p.2 0 0 0 [] []

/-- The irreducible factors of `(φ p₁, φ p₂)`. -/
def children (k : Nat) (p : W × W) : List (W × W) := split (img k p.1, img k p.2)

/-! ## Balance and concatenation -/

/-- Letters `0, 1, 2` are the only ones that occur. -/
def Letters (w : W) : Prop := ∀ a ∈ w, a < 3

theorem bal_iff (u v : W) :
    bal u v = true ↔ u.count 0 = v.count 0 ∧ u.count 1 = v.count 1 ∧ u.count 2 = v.count 2 := by
  simp [bal, and_assoc]

theorem splitAux_bal : ∀ (n : Nat) (u v au av : W), ∀ c ∈ splitAux n u v au av, bal c.1 c.2 = true
  | 0, _, _, _, _ => by simp [splitAux]
  | n + 1, u, v, au, av => by
    intro c hc
    match u, v with
    | [], _ => simp [splitAux] at hc
    | _ :: _, [] => simp [splitAux] at hc
    | a :: u', b :: v' =>
      simp only [splitAux] at hc
      split at hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · assumption
        · exact splitAux_bal n u' v' [] [] c hc
      · exact splitAux_bal n u' v' _ _ c hc

theorem count_snoc_int (w : W) (a i : Nat) :
    ((w ++ [a]).count i : Int) = w.count i + (if a = i then 1 else 0) := by
  rw [List.count_append]
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem splitGo_eq : ∀ (u v ru rv : W) (d0 d1 d2 : Int),
    d0 = (ru.count 0 : Int) - rv.count 0 → d1 = (ru.count 1 : Int) - rv.count 1 →
    d2 = (ru.count 2 : Int) - rv.count 2 →
    splitGo u v d0 d1 d2 ru rv = splitAux u.length u v ru.reverse rv.reverse
  | [], v, ru, rv, d0, d1, d2 => by intros; cases v <;> simp [splitGo, splitAux]
  | a :: u, [], ru, rv, d0, d1, d2 => by intros; simp [splitGo, splitAux]
  | a :: u, b :: v, ru, rv, d0, d1, d2 => by
    intro h0 h1 h2
    have key : (d0 + dlt a b 0 = 0 ∧ d1 + dlt a b 1 = 0 ∧ d2 + dlt a b 2 = 0) ↔
        bal (ru.reverse ++ [a]) (rv.reverse ++ [b]) = true := by
      rw [bal_iff]
      have e : ∀ i, ((ru.reverse ++ [a]).count i : Int) - (rv.reverse ++ [b]).count i =
          ((ru.count i : Int) - rv.count i) + dlt a b i := by
        intro i
        rw [count_snoc_int, count_snoc_int, List.count_reverse, List.count_reverse]
        unfold dlt; ring
      constructor
      · rintro ⟨e0, e1, e2⟩
        refine ⟨?_, ?_, ?_⟩ <;> [have := e 0; have := e 1; have := e 2] <;> omega
      · rintro ⟨e0, e1, e2⟩
        refine ⟨?_, ?_, ?_⟩ <;> [have := e 0; have := e 1; have := e 2] <;> omega
    simp only [splitGo, splitAux, List.length_cons]
    by_cases hc : d0 + dlt a b 0 = 0 ∧ d1 + dlt a b 1 = 0 ∧ d2 + dlt a b 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (key.mp hc))]
      rw [splitGo_eq u v [] [] 0 0 0 (by simp) (by simp) (by simp)]
      simp [List.reverse_cons]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (key.mpr h)))]
      rw [splitGo_eq u v (a :: ru) (b :: rv) _ _ _ (by rw [h0]; simp [List.count_cons, dlt]; split_ifs <;> simp_all <;> omega)
        (by rw [h1]; simp [List.count_cons, dlt]; split_ifs <;> simp_all <;> omega)
        (by rw [h2]; simp [List.count_cons, dlt]; split_ifs <;> simp_all <;> omega)]
      simp [List.reverse_cons]

theorem split_spec (p : W × W) : split p = splitAux p.1.length p.1 p.2 [] [] := by
  unfold split
  rw [splitGo_eq p.1 p.2 [] [] 0 0 0 (by simp) (by simp) (by simp)]
  rfl

theorem split_bal (p : W × W) : ∀ c ∈ split p, bal c.1 c.2 = true := by
  rw [split_spec]; exact splitAux_bal _ _ _ _ _

theorem count_append_eq {x y x' y' : W} (a : Nat) (h : (x ++ y).count a = (x' ++ y').count a)
    (h' : x.count a = x'.count a) : y.count a = y'.count a := by
  rw [List.count_append, List.count_append] at h; omega

/-- Concatenating the factors returns the pair, when the whole pair is
balanced and the accumulator carries no balanced prefix. -/
theorem splitAux_flatten : ∀ (n : Nat) (u v au av : W), u.length = n → v.length = n →
    au.length = av.length → (au = [] ∨ bal au av = false) → Letters (au ++ u) → Letters (av ++ v) →
    bal (au ++ u) (av ++ v) = true →
    ((splitAux n u v au av).map Prod.fst).flatten = au ++ u ∧
      ((splitAux n u v au av).map Prod.snd).flatten = av ++ v
  | 0, u, v, au, av => by
    intro hu hv hl hacc lu lv hb
    rw [List.length_eq_zero_iff] at hu hv
    subst hu hv
    simp only [List.append_nil] at hb ⊢
    rcases hacc with h | h
    · subst h
      have : av = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
      subst this; simp [splitAux]
    · rw [hb] at h; exact absurd h (by simp)
  | n + 1, u, v, au, av => by
    intro hu hv hl hacc lu lv hb
    match u, v, hu, hv with
    | a :: u', b :: v', hu, hv =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
      have lu' : Letters (au ++ [a] ++ u') := by simpa using lu
      have lv' : Letters (av ++ [b] ++ v') := by simpa using lv
      have hb' : bal (au ++ [a] ++ u') (av ++ [b] ++ v') = true := by simpa using hb
      simp only [splitAux]
      split
      · rename_i hab
        obtain ⟨e0, e1, e2⟩ := (bal_iff _ _).mp hb'
        obtain ⟨f0, f1, f2⟩ := (bal_iff _ _).mp hab
        have hrest : bal u' v' = true :=
          (bal_iff _ _).mpr ⟨count_append_eq 0 e0 f0, count_append_eq 1 e1 f1, count_append_eq 2 e2 f2⟩
        have ih := splitAux_flatten n u' v' [] [] hu hv rfl (Or.inl rfl)
          (fun x hx => lu' x (List.mem_append_right _ hx))
          (fun x hx => lv' x (List.mem_append_right _ hx)) (by simpa using hrest)
        simp only [List.map_cons, List.flatten_cons, ih.1, ih.2, List.nil_append]
        exact ⟨by simp, by simp⟩
      · rename_i hab
        have ih := splitAux_flatten n u' v' (au ++ [a]) (av ++ [b]) hu hv (by simp [hl])
          (Or.inr (by simpa using hab)) lu' lv' hb'
        simpa using ih

theorem split_flatten (p : W × W) (hl : p.1.length = p.2.length) (h1 : Letters p.1)
    (h2 : Letters p.2) (hb : bal p.1 p.2 = true) :
    ((split p).map Prod.fst).flatten = p.1 ∧ ((split p).map Prod.snd).flatten = p.2 := by
  have := splitAux_flatten p.1.length p.1 p.2 [] [] rfl hl.symm rfl (Or.inl rfl)
    (by simpa using h1) (by simpa using h2) (by simpa using hb)
  rw [split_spec]
  simpa using this

/-! ## Certificate semantics and checkers -/

/-- `Γ` is closed under the lifted morphism. -/
def Closed (k : Nat) (G : List (W × W)) : Prop := ∀ p ∈ G, ∀ c ∈ children k p, c ∈ G

/-- Some iterate of the lifted morphism reaches a coincidence. -/
inductive Reach (k : Nat) : W × W → Prop
  | coin {p : W × W} : p.1 = p.2 → Reach k p
  | step {p c : W × W} : c ∈ children k p → Reach k c → Reach k p

/-- Generated from the seed's factors by the lifted morphism. -/
inductive Gen (k : Nat) (seed : W × W) : W × W → Prop
  | base {c : W × W} : c ∈ split seed → Gen k seed c
  | step {p c : W × W} : Gen k seed p → c ∈ children k p → Gen k seed c

def closedB (k : Nat) (G : List (W × W)) : Bool :=
  G.all fun p => (children k p).all fun c => G.contains c

def rankB (k : Nat) (G : List (W × W)) (R : List Nat) : Bool :=
  (G.zip R).all fun x => if x.2 = 0 then x.1.1 == x.1.2 else
    (children k x.1).any fun c => (G.zip R).contains (c, x.2 - 1)

def depthB (k : Nat) (seed : W × W) (G : List (W × W)) (D : List Nat) : Bool :=
  (G.zip D).all fun x => if x.2 = 0 then (split seed).contains x.1 else
    (G.zip D).any fun y => y.2 + 1 == x.2 && (children k y.1).contains x.1

theorem closed_of_closedB {k : Nat} {G : List (W × W)} (h : closedB k G = true) : Closed k G := by
  intro p hp c hc
  simp only [closedB, List.all_eq_true, List.contains_iff_mem] at h
  exact h p hp c hc

theorem exists_mem_zip {G : List (W × W)} {R : List Nat} (hl : G.length = R.length) {p : W × W}
    (hp : p ∈ G) : ∃ r, (p, r) ∈ G.zip R := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  refine ⟨R[i]'(hl ▸ hi), ?_⟩
  have : i < (G.zip R).length := by simp [hl] at hi ⊢; omega
  have e := List.getElem_mem this
  simpa [List.getElem_zip] using e

theorem reach_of_rankB {k : Nat} {G : List (W × W)} {R : List Nat} (h : rankB k G R = true)
    (hl : G.length = R.length) : ∀ p ∈ G, Reach k p := by
  have key : ∀ r p, (p, r) ∈ G.zip R → Reach k p := by
    intro r
    induction r with
    | zero =>
      intro p hp
      simp only [rankB, List.all_eq_true] at h
      have := h _ hp
      simp at this
      exact Reach.coin this
    | succ r ih =>
      intro p hp
      simp only [rankB, List.all_eq_true] at h
      have := h _ hp
      simp only [Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true, List.contains_iff_mem,
        Nat.add_sub_cancel] at this
      obtain ⟨c, hc, hcz⟩ := this
      exact Reach.step hc (ih c hcz)
  intro p hp
  obtain ⟨r, hr⟩ := exists_mem_zip hl hp
  exact key r p hr

theorem gen_of_depthB {k : Nat} {seed : W × W} {G : List (W × W)} {D : List Nat}
    (h : depthB k seed G D = true) (hl : G.length = D.length) : ∀ p ∈ G, Gen k seed p := by
  have key : ∀ d p, (p, d) ∈ G.zip D → Gen k seed p := by
    intro d
    induction d with
    | zero =>
      intro p hp
      simp only [depthB, List.all_eq_true] at h
      have := h _ hp
      simp at this
      exact Gen.base this
    | succ d ih =>
      intro p hp
      simp only [depthB, List.all_eq_true] at h
      have := h _ hp
      simp only [Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem, Nat.add_right_cancel_iff] at this
      obtain ⟨⟨q, e⟩, hq, rfl, hc⟩ := this
      exact Gen.step (ih q hq) hc
  intro p hp
  obtain ⟨d, hd⟩ := exists_mem_zip hl hp
  exact key d p hd

/-! ## Binding to the literal substitution and its fixed word -/

theorem s1_val (k : Nat) (a : Fin 3) : (substitution k a).map Fin.val = s1 k a := by
  fin_cases a <;> simp [substitution, s1, Psc.ParameterFamilyWords.ones, List.map_replicate]

/-- The literal `σ_k²`, read on encoded letters, is `img k`. -/
theorem img_val (k : Nat) (w : List (Fin 3)) :
    ((subst (substitution k))^[2] w).map Fin.val = img k (w.map Fin.val) := by
  have e1 : ∀ v : List (Fin 3), (subst (substitution k) v).map Fin.val =
      ((v.map Fin.val).map (s1 k)).flatten := by
    intro v
    induction v with
    | nil => simp [subst]
    | cons a v ih =>
      simp only [subst] at ih ⊢
      rw [List.map_cons, List.flatten_cons, List.map_append, ih, s1_val]
      rfl
  have e2 : ∀ x : W, (((x.map (s1 k)).flatten).map (s1 k)).flatten = (x.map (sq k)).flatten := by
    intro x
    induction x with
    | nil => rfl
    | cons a x ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih]
      rfl
  show (subst (substitution k) (subst (substitution k) w)).map Fin.val = _
  rw [e1, e1, img, ← e2]

/-- Prefixes of the fixed word, read on encoded letters, are prefixes of
`img k (img k [0])`. -/
theorem pref_val (k L : Nat) (hL : L ≤ ((subst (substitution k))^[2 * 2] [0]).length) :
    (Psc.BetaFamilyFixedWord.pref k L).map Fin.val = (img k (img k [0])).take L := by
  have h := Psc.FixedPointLimit.ofFn_limit_eq_take (substitution k)
    (Psc.BetaFamilyFixedWord.seed_prefix k) (Psc.BetaFamilyFixedWord.growth k) (n := 2) hL
  have e : (subst (substitution k))^[2 * 2] [0] =
      (subst (substitution k))^[2] ((subst (substitution k))^[2] [0]) := by
    rw [← Function.iterate_add_apply]
  unfold Psc.BetaFamilyFixedWord.pref Psc.BetaFamilyFixedWord.word
  rw [h, List.map_take, e, img_val, img_val]
  rfl

theorem iter4_val (k : Nat) :
    ((subst (substitution k))^[2 * 2] [0]).map Fin.val = img k (img k [0]) := by
  have e : (subst (substitution k))^[2 * 2] [0] =
      (subst (substitution k))^[2] ((subst (substitution k))^[2] [0]) := by
    rw [← Function.iterate_add_apply]
  rw [e, img_val, img_val]
  rfl

/-- A prefix of the fixed word, read on encoded letters, from `img k (img k [0])`. -/
theorem pref_eq (k L : Nat) (hL : L ≤ (img k (img k [0])).length) :
    (Psc.BetaFamilyFixedWord.pref k L).map Fin.val = (img k (img k [0])).take L := by
  apply pref_val
  rw [← List.length_map (f := Fin.val), iter4_val]
  exact hL

/-! ## The certificate bundle -/

/-- The lifted morphism concatenates back to the image. -/
def liftB (k : Nat) (G : List (W × W)) : Bool :=
  G.all fun p => ((children k p).map Prod.fst).flatten == img k p.1 &&
    ((children k p).map Prod.snd).flatten == img k p.2

theorem lifted_of_liftB {k : Nat} {G : List (W × W)} (h : liftB k G = true) :
    ∀ p ∈ G, ((children k p).map Prod.fst).flatten = img k p.1 ∧
      ((children k p).map Prod.snd).flatten = img k p.2 := by
  intro p hp
  simp only [liftB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h p hp

theorem bal_of_gen {k : Nat} {seed p : W × W} (h : Gen k seed p) : bal p.1 p.2 = true := by
  cases h with
  | base hc => exact split_bal _ _ hc
  | step _ hc => exact split_bal _ _ hc

/-- Everything Lemma 8 of Kebis–Luca–Ouaknine–Scoones–Worrell asks of the
balanced-pair algorithm for `φ = σ_k²` on input `x = 0`: `0 y 0` is a prefix of
the fixed word, and the algorithm's output on `(0y, y0)` is finite, closed,
lifted by concatenation, balanced and satisfies the coincidence condition. -/
structure Certificate (k : Nat) (seed : W × W) (G : List (W × W)) : Prop where
  seed_shape : ∃ y, seed = ([0] ++ y, y ++ [0])
  seed_prefix : (Psc.BetaFamilyFixedWord.pref k (seed.1.length + 1)).map Fin.val = seed.1 ++ [0]
  seed_in : ∀ c ∈ split seed, c ∈ G
  closed : Closed k G
  lifted : ∀ p ∈ G, ((children k p).map Prod.fst).flatten = img k p.1 ∧
    ((children k p).map Prod.snd).flatten = img k p.2
  balanced : ∀ p ∈ G, bal p.1 p.2 = true
  coincidence : ∀ p ∈ G, Reach k p
  generated : ∀ p ∈ G, Gen k seed p

/-- Assemble a certificate from Boolean checks. -/
theorem certificate_of_checks {k : Nat} {y : W} {G : List (W × W)} {R D : List Nat}
    (hpre : (img k (img k [0])).take (y.length + 2) = [0] ++ y ++ [0])
    (hlen : y.length + 2 ≤ (img k (img k [0])).length)
    (hseed : (split ([0] ++ y, y ++ [0])).all G.contains = true)
    (hc : closedB k G = true) (hl : liftB k G = true)
    (hr : rankB k G R = true) (hd : depthB k ([0] ++ y, y ++ [0]) G D = true)
    (hR : G.length = R.length) (hD : G.length = D.length) :
    Certificate k ([0] ++ y, y ++ [0]) G := by
  have hgen := gen_of_depthB hd hD
  refine ⟨⟨y, rfl⟩, ?_, ?_, closed_of_closedB hc, lifted_of_liftB hl,
    fun p hp => bal_of_gen (hgen p hp), reach_of_rankB hr hR, hgen⟩
  · have e : ([0] ++ y).length + 1 = y.length + 2 := by simp
    rw [e, pref_eq k _ hlen, hpre]
  · intro c hc'
    simp only [List.all_eq_true, List.contains_iff_mem] at hseed
    exact hseed c hc'

end Psc.BetaFamilyBalancedPairs
