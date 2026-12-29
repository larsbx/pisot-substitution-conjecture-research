import GenericSoundness
import GeometryChecks

namespace Psc.GenericReflection
open Psc.GenericCoincidence

theorem eval_add (x : ℝ) (p q : Poly) :
    horner x (addP p q) = horner x p + horner x q := by
  induction p generalizing q with
  | nil => simp [addP, horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addP, horner]
    | cons b q => simp [addP, horner, ih]; ring


theorem eval_scale (x : ℝ) (a : ℚ) (p : Poly) :
    horner x (scaleP a p) = (a:ℝ)*horner x p := by
  induction p with
  | nil => simp [scaleP, horner]
  | cons b p ih =>
    simp only [scaleP, List.map_cons, horner] at ih ⊢
    rw [ih]
    push_cast
    ring


theorem eval_sub (x : ℝ) (p q : Poly) :
    horner x (subP p q) = horner x p - horner x q := by
  simp [subP, eval_add, eval_scale, sub_eq_add_neg]


theorem eval_mul (x : ℝ) (p q : Poly) :
    horner x (mulP p q) = horner x p * horner x q := by
  induction p with
  | nil => simp [mulP, horner]
  | cons a p ih =>
    rw [mulP, eval_add, eval_scale]
    simp [horner, ih]; ring


theorem zeroP_sound (x : ℝ) (p : Poly) (h : zeroP p = true) : horner x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have hp : zeroP p = true := (Bool.and_eq_true_iff.mp h).2
    simp [horner,ha,ih hp]


theorem checkedRem_sound (f p r : Poly) (x : ℝ) (hx : horner x f = 0)
    (h : checkedRem f p = some r) : horner x p = horner x r := by
  unfold checkedRem at h
  split at h
  · simpa using congrArg (horner x) (Option.some.inj h)
  · let qr := divideCandidate f p.length p []
    change (if zeroP (subP p (addP (mulP qr.1 f) qr.2)) then some qr.2 else none) = some r at h
    split at h
    · rename_i hcheck
      have hr := zeroP_sound x _ hcheck
      rw [eval_sub, eval_add, eval_mul, hx, mul_zero, zero_add] at hr
      have hh := Option.some.inj h
      rw [hh] at hr
      exact sub_eq_zero.mp hr
    · simp at h


theorem evalQ_cast (x : ℚ) (p : Poly) : (evalQ x p : ℝ) = horner (x:ℝ) p := by
  induction p with
  | nil => simp [evalQ,horner]
  | cons a p ih => simp [evalQ,horner,ih]


def Root (f : FieldInput) (x : ℝ) : Prop :=
  1 < x ∧ (f.lo:ℝ) ≤ x ∧ x ≤ (f.hi:ℝ) ∧ horner x f.modulus = 0


theorem signAt_sound (f : FieldInput) (x : ℝ) (hx : Root f x) (p : Poly) (s : Int)
    (h : signAt f p = some s) :
    (s = 1 ∧ 0 < horner x p) ∨ (s = -1 ∧ horner x p < 0) ∨
    (s = 0 ∧ horner x p = 0) := by
  unfold signAt at h
  cases hr : checkedRem f.modulus p with
  | none => simp [hr] at h
  | some r =>
    have he := checkedRem_sound _ _ _ _ hx.2.2.2 hr
    rw [he]
    simp only [hr] at h
    split at h
    · rename_i hz
      simp at h
      subst s
      exact Or.inr (Or.inr ⟨rfl,zeroP_sound x r hz⟩)
    · exact sign_sound _ _ x hx.2.1 hx.2.2.1 r s h


theorem eqAt_sound (f : FieldInput) (x : ℝ) (hx : Root f x) (p q : Poly)
    (h : eqAt f p q = true) : horner x p = horner x q := by
  have hh := signAt_sound f x hx (subP p q) 0 (beq_iff_eq.mp h)
  rcases hh with h | h | h
  · omega
  · omega
  · rw [eval_sub] at h
    exact sub_eq_zero.mp h.2


#print axioms checkedRem_sound


#print axioms signAt_sound

#print axioms eqAt_sound

theorem eval_sum (x : ℝ) (ps : List Poly) :
    horner x (sumP ps) = (ps.map (horner x)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change horner x (addP p (sumP ps)) = horner x p + (ps.map (horner x)).sum
    rw [eval_add,ih]


theorem minP_sound (f : FieldInput) (x : ℝ) (hx : Root f x) (p q r : Poly)
    (h : minP f p q = some r) : horner x r = min (horner x p) (horner x q) := by
  unfold minP at h
  cases hs : signAt f (subP p q) with
  | none => simp [hs] at h
  | some s =>
    have hh := signAt_sound f x hx _ _ hs
    rw [eval_sub] at hh
    simp only [hs] at h
    rcases hh with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | ⟨rfl,hh⟩
    · simp at h
      rw [← h,min_eq_right (le_of_lt (sub_pos.mp hh))]
    · simp at h
      rw [← h,min_eq_left (le_of_lt (sub_neg.mp hh))]
    · simp at h
      rw [← h,min_eq_left (le_of_eq (sub_eq_zero.mp hh))]


theorem maxP_sound (f : FieldInput) (x : ℝ) (hx : Root f x) (p q r : Poly)
    (h : maxP f p q = some r) : horner x r = max (horner x p) (horner x q) := by
  unfold maxP at h
  cases hs : signAt f (subP p q) with
  | none => simp [hs] at h
  | some s =>
    have hh := signAt_sound f x hx _ _ hs
    rw [eval_sub] at hh
    simp only [hs] at h
    rcases hh with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | ⟨rfl,hh⟩
    · simp at h
      rw [← h,max_eq_left (le_of_lt (sub_pos.mp hh))]
    · simp at h
      rw [← h,max_eq_right (le_of_lt (sub_neg.mp hh))]
    · simp at h
      rw [← h,max_eq_right (le_of_eq (sub_eq_zero.mp hh))]


theorem contextOK_scaling (c : Context) (x : ℝ) (hx : Root c.field x)
    (h : contextOK c = true) (a : Nat) (ha : a < c.words.size) :
    0 < horner x (lenP c a) ∧
    lengthOf (fun b => horner x (lenP c b)) (c.words[a]?.getD []) =
      x * horner x (lenP c a) := by
  simp only [contextOK,Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true] at hh
  have hp := signAt_sound c.field x hx (lenP c a) 1 (beq_iff_eq.mp hh.1.2)
  have he := eqAt_sound c.field x hx _ _ hh.2
  simp [wordP,eval_sum,List.map_map,Function.comp_def,horner] at he
  rcases hp with hp | hp | hp
  · exact ⟨hp.2,he⟩
  · omega
  · omega


noncomputable def realMass (c : Context) (x : ℝ) (p : Packet) : ℝ :=
  let w := horner x (shiftP c p)
  max 0 (min (horner x (lenP c p.top)) (w+horner x (lenP c p.bottom)) - max 0 w)


theorem massP_sound (c : Context) (x : ℝ) (hx : Root c.field x)
    (p : Packet) (r : Poly) (h : massP c p = some r) :
    horner x r = realMass c x p := by
  unfold massP at h
  cases hr : minP c.field (lenP c p.top) (addP (shiftP c p) (lenP c p.bottom)) with
  | none => simp [hr] at h
  | some a =>
    cases hl : maxP c.field [] (shiftP c p) with
    | none => simp [hr,hl] at h
    | some b =>
      simp only [hr,hl] at h
      have ha := minP_sound c.field x hx _ _ _ hr
      have hb := maxP_sound c.field x hx _ _ _ hl
      have hh := maxP_sound c.field x hx _ _ _ h
      simp only [eval_add,eval_sub,horner] at ha hb hh
      rw [hh,ha,hb]
      rfl


theorem positiveMass_sound (c : Context) (x : ℝ) (hx : Root c.field x)
    (p : Packet) (m : Option Poly) (h : positiveMass c p = some m) :
    match m with
    | none => realMass c x p = 0
    | some r => 0 < realMass c x p ∧ horner x r = realMass c x p := by
  unfold positiveMass at h
  cases hr : massP c p with
  | none => simp [hr] at h
  | some r =>
    cases hs : signAt c.field r with
    | none => simp [hr,hs] at h
    | some s =>
      have hm := massP_sound c x hx p r hr
      have hh := signAt_sound c.field x hx r s hs
      simp only [hr,hs] at h
      rcases hh with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | ⟨rfl,hh⟩
      · simp at h
        subst m
        exact ⟨by simpa only [hm] using hh,hm⟩
      · simp at h
      · simp at h
        subst m
        exact hm.symm.trans hh


theorem offsetOK_sound (c : Context) (x : ℝ) (hx : Root c.field x)
    (p : Packet) (i j : Nat) (h : offsetOK c p i j = true) :
    horner x (shiftP c (child c p i j)) =
      x * horner x (shiftP c p) +
      lengthOf (fun a => horner x (lenP c a)) ((c.words[p.bottom]?.getD []).take j) -
      lengthOf (fun a => horner x (lenP c a)) ((c.words[p.top]?.getD []).take i) := by
  have he := eqAt_sound c.field x hx _ _ h
  simpa [wordP,eval_sum,lengthOf,List.map_map,Function.comp_def,eval_add,eval_sub,horner] using he


def PairSem (c : Context) (rows : Array Row) (r : Row) (ij : Nat × Nat) (x : ℝ) : Prop :=
  let p := child c r.packet ij.1 ij.2
  (realMass c x p = 0 ∧ atPair r ij = [] ∧ r.loss ≠ some ij) ∨
  (0 < realMass c x p ∧
    ((diagonal p = true ∧ atPair r ij = [] ∧ r.loss.isSome = true) ∨
     (diagonal p = false ∧ ∃ e, atPair r ij = [e] ∧
       rows[e.target]?.map Row.packet = some p ∧ r.loss ≠ some ij)))


theorem pairOK_sound (c : Context) (rows : Array Row) (r : Row) (ij : Nat × Nat)
    (x : ℝ) (hx : Root c.field x) (h : pairOK c rows r ij = true) :
    PairSem c rows r ij x := by
  let p := child c r.packet ij.1 ij.2
  simp only [pairOK,Bool.and_eq_true] at h
  have hh := h.2
  change (match positiveMass c p with
    | none => false
    | some none => (atPair r ij).isEmpty && r.loss != some ij
    | some (some _) => if diagonal p then (atPair r ij).isEmpty && r.loss.isSome
      else match atPair r ij with
      | [e] => decide (rows[e.target]?.map Row.packet = some p) && r.loss != some ij
      | _ => false) = true at hh
  unfold PairSem
  cases hm : positiveMass c p with
  | none => simp [hm] at hh
  | some mass =>
    have hs := positiveMass_sound c x hx p mass hm
    cases mass with
    | none =>
      simp [hm] at hh
      exact Or.inl ⟨hs,hh⟩
    | some m =>
      by_cases hd : diagonal p = true
      · simp [hm,hd] at hh
        exact Or.inr ⟨hs.1,Or.inl ⟨hd,hh⟩⟩
      · have hd' : diagonal p = false := Bool.eq_false_iff.mpr hd
        cases he : atPair r ij with
        | nil => simp [hm,hd',he] at hh
        | cons e tail =>
          cases tail with
          | nil =>
            simp [hm,hd',he] at hh
            obtain ⟨⟨t,ht,hp⟩,hl⟩ := hh
            have ht' : rows[e.target]?.map Row.packet = some p := by
              rw [ht]
              exact congrArg some hp
            exact Or.inr ⟨hs.1,Or.inr ⟨hd',e,rfl,ht',hl⟩⟩
          | cons e' rest => simp [hm,hd',he] at hh


theorem rowOK_pairs (c : Context) (rows : Array Row) (r : Row) (x : ℝ)
    (hx : Root c.field x) (h : rowOK c rows r = true) (ij : Nat × Nat)
    (hi : ij ∈ pairs c r.packet) : PairSem c rows r ij x := by
  simp only [rowOK,Bool.and_eq_true] at h
  have hh := h.1.1.1.2
  exact pairOK_sound c rows r ij x hx (List.all_eq_true.mp hh ij hi)


theorem rowOK_offset (c : Context) (rows : Array Row) (r : Row)
    (x : ℝ) (hx : Root c.field x) (h : rowOK c rows r = true)
    (ij : Nat × Nat) (hi : ij ∈ pairs c r.packet) :
    horner x (shiftP c (child c r.packet ij.1 ij.2)) =
      x * horner x (shiftP c r.packet) +
      lengthOf (fun a => horner x (lenP c a)) ((c.words[r.packet.bottom]?.getD []).take ij.2) -
      lengthOf (fun a => horner x (lenP c a)) ((c.words[r.packet.top]?.getD []).take ij.1) := by
  simp only [rowOK,Bool.and_eq_true] at h
  have hp := List.all_eq_true.mp h.1.1.1.2 ij hi
  simp only [pairOK,Bool.and_eq_true] at hp
  exact offsetOK_sound c x hx _ _ _ hp.1

theorem rowOK_edge_indices (c : Context) (rows : Array Row) (r : Row)
    (h : rowOK c rows r = true) (e : Edge) (he : e ∈ r.edges) :
    (e.i,e.j) ∈ pairs c r.packet := by
  simp only [rowOK,Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h.1.1.2 e he)

theorem rowOK_loss (c : Context) (rows : Array Row) (r : Row)
    (x : ℝ) (hx : Root c.field x) (h : rowOK c rows r = true)
    (ij : Nat × Nat) (hl : r.loss = some ij) :
    diagonal (child c r.packet ij.1 ij.2) = true ∧
      0 < realMass c x (child c r.packet ij.1 ij.2) := by
  have hh := h
  simp only [rowOK,Bool.and_eq_true,hl] at hh
  have hi := List.contains_iff_mem.mp hh.1.2
  have hp := rowOK_pairs c rows r x hx h ij hi
  unfold PairSem at hp
  rcases hp with ⟨_,_,hn⟩ | ⟨hm,hs⟩
  · exact (hn hl).elim
  · rcases hs with ⟨hd,_,_⟩ | ⟨_,e,_,_,hn⟩
    · exact ⟨hd,hm⟩
    · exact (hn hl).elim

theorem rowOK_mass (c : Context) (rows : Array Row) (r : Row) (x : ℝ)
    (hx : Root c.field x) (h : rowOK c rows r = true) :
    0 < realMass c x r.packet ∧ horner x r.mass = realMass c x r.packet := by
  simp only [rowOK,Bool.and_eq_true] at h
  have hh := h.1.1.1.1.2
  cases hm : positiveMass c r.packet with
  | none => simp [hm] at hh
  | some m =>
    cases m with
    | none => simp [hm] at hh
    | some p =>
      simp only [hm] at hh
      have hs := positiveMass_sound c x hx _ _ hm
      exact ⟨hs.1,(eqAt_sound c.field x hx _ _ hh).trans hs.2⟩


theorem sum_mapM_mass (c : Context) (x : ℝ) (hx : Root c.field x)
    (ps : List Packet) (ms : List Poly)
    (h : ps.mapM (massP c) = some ms) :
    horner x (sumP ms) = (ps.map (realMass c x)).sum := by
  induction ps generalizing ms with
  | nil =>
    simp at h
    subst ms
    rfl
  | cons p ps ih =>
    cases hp : massP c p with
    | none => simp [hp] at h
    | some m =>
      cases hs : ps.mapM (massP c) with
      | none => simp [hp,hs] at h
      | some rest =>
        simp [hp,hs] at h
        subst ms
        have he := massP_sound c x hx p m hp
        change horner x (addP m (sumP rest)) = realMass c x p + (ps.map (realMass c x)).sum
        rw [eval_add, he, ih rest hs]


theorem subdivisionOK_sound (c : Context) (r : Row) (x : ℝ)
    (hx : Root c.field x) (h : subdivisionOK c r = true) :
    ((pairs c r.packet).map (fun ij => realMass c x (child c r.packet ij.1 ij.2))).sum =
      x * horner x r.mass := by
  unfold subdivisionOK at h
  cases hm : (pairs c r.packet).mapM (fun ij => massP c (child c r.packet ij.1 ij.2)) with
  | none => simp [hm] at h
  | some ms =>
    simp only [hm] at h
    have hh := eqAt_sound c.field x hx _ _ h
    have hm' : ((pairs c r.packet).map (fun ij => child c r.packet ij.1 ij.2)).mapM (massP c) = some ms := by
      simpa [List.mapM_map,Function.comp_def] using hm
    have hs := sum_mapM_mass c x hx _ _ hm'
    simp only [List.map_map,Function.comp_def] at hs
    simpa [horner] using hs.symm.trans hh


#print axioms contextOK_scaling

#print axioms massP_sound

#print axioms positiveMass_sound

#print axioms offsetOK_sound

#print axioms pairOK_sound

#print axioms rowOK_pairs

#print axioms rowOK_offset
#print axioms rowOK_edge_indices
#print axioms rowOK_loss
#print axioms rowOK_mass

#print axioms subdivisionOK_sound

noncomputable def realRetained (x : ℝ) (rows : Array Row) : Nat → Array ℝ
  | 0 => rows.map (fun r => horner x r.mass)
  | n+1 =>
    let v := realRetained x rows n
    rows.map (fun r => (r.edges.map (fun e => v[e.target]?.getD 0)).sum)


theorem get_eval (x : ℝ) (v : Array Poly) (i : Nat) :
    horner x (pget v i) = (v.map (horner x))[i]?.getD 0 := by
  simp only [pget,Array.getElem?_map]
  cases v[i]? with
  | none => rfl
  | some p => rfl


theorem retained_eval (x : ℝ) (rows : Array Row) (n : Nat) :
    (retained rows n).map (horner x) = realRetained x rows n := by
  induction n with
  | zero => simp [retained,realRetained,Array.map_map,Function.comp_def]
  | succ n ih =>
    simp only [retained,realRetained,Array.map_map,Function.comp_def]
    congr 1
    funext r
    simp only [eval_sum,List.map_map,Function.comp_def,get_eval,ih]


theorem shiftN_eval (x : ℝ) (p : Poly) (n : Nat) :
    horner x (shiftN p n) = x^n * horner x p := by
  induction n with
  | zero => simp [shiftN]
  | succ n ih => simp [shiftN,horner,ih,pow_succ]; ring


theorem nonnegAt_sound (f : FieldInput) (x : ℝ) (hx : Root f x) (p : Poly)
    (h : nonnegAt f p = true) : 0 ≤ horner x p := by
  simp [nonnegAt] at h
  rcases h with h | h
  · rcases signAt_sound f x hx p 0 h with h | h | h
    · omega
    · omega
    · rw [h.2]
  · rcases signAt_sound f x hx p 1 h with h | h | h
    · exact le_of_lt h.2
    · omega
    · omega


theorem blockOK_sound (c : Context) (rows : Array Row) (D : Nat) (num den : ℚ)
    (x : ℝ) (hx : Root c.field x) (h : blockOK c rows D num den = true)
    (i : Nat) (hi : i < rows.size) :
    (realRetained x rows D)[i]?.getD 0 / x^D ≤
      ((num/den : ℚ):ℝ) * horner x rows[i]!.mass := by
  simp only [blockOK,Bool.and_eq_true] at h
  have hh := h
  have hn : 0 < D ∧ 0 < num ∧ num < den := of_decide_eq_true hh.1
  have hp := List.all_eq_true.mp hh.2 i (List.mem_range.mpr hi)
  have he := nonnegAt_sound c.field x hx _ hp
  rw [eval_sub,eval_scale,eval_scale,shiftN_eval,get_eval,retained_eval] at he
  apply block_bound x (horner x rows[i]!.mass) _ D num den
  · exact zero_lt_one.trans hx.1
  · exact hn.2.1.trans hn.2.2
  · exact sub_nonneg.mp he


theorem inputOK_block (a : Input) (h : inputOK a = true) (x : ℝ)
    (hx : Root a.ctx.field x) (i : Nat) (hi : i < a.rows.size) :
    (realRetained x a.rows a.depth)[i]?.getD 0 / x^a.depth ≤
      ((a.num/a.den : ℚ):ℝ) * horner x a.rows[i]!.mass := by
  simp only [inputOK,Bool.and_eq_true] at h
  exact blockOK_sound _ _ _ _ _ x hx h.2 i hi


theorem inputOK_rows (a : Input) (h : inputOK a = true) (i : Nat)
    (hi : i < a.rows.size) : rowOK a.ctx a.rows a.rows[i] = true := by
  simp only [inputOK,Bool.and_eq_true] at h
  exact (Bool.and_eq_true_iff.mp ((Array.all_eq_true.mp h.1.1.2) i hi)).1


theorem inputOK_seeds (a : Input) (h : inputOK a = true) (p : Packet)
    (hp : p ∈ a.seeds) : ∃ i : Nat, ∃ hi : i < a.rows.size, a.rows[i].packet = p := by
  simp only [inputOK,Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.1.1.1.2 p hp
  obtain ⟨i,hi,he⟩ := Array.any_eq_true.mp hh
  exact ⟨i,hi,of_decide_eq_true he⟩


theorem inputOK_rank (a : Input) (h : inputOK a = true)
    (i : Fin (rankData a.rows).size) :
    Psc.GenericRank.Path
      (fun u v => v ∈ Psc.GenericRank.rowTargets (rankData a.rows) u)
      (fun u => (rankData a.rows)[u].loss = true) i (rankData a.rows)[i].rank := by
  simp only [inputOK,Bool.and_eq_true] at h
  exact Psc.GenericRank.checkInput_sound _ h.1.2 i


#print axioms retained_eval

#print axioms blockOK_sound


#print axioms inputOK_block

#print axioms inputOK_rows

#print axioms inputOK_seeds

#print axioms inputOK_rank

end Psc.GenericReflection
