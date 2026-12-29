import PscVerif.BetaFamilyBalancedPairs
import PscVerif.TerminationFactors

/-! Transfer a finite certificate for the actual square substitution to the
single-step literal balanced-pair graph. No KLOSW transcendence implication
is used. -/

namespace Psc.ParameterFamilyKOne

open Psc.Binomial Psc.Reduction Psc.Descendants Psc.StrictSystem
open Psc.ParameterFamilyRows (substitution)
open Psc.BetaFamilyBalancedPairs (bal bal_iff split splitAux split_spec img img_val Reach Certificate)

abbrev Word := List (Fin 3)
abbrev Pair := Word × Word

def encode (p : Pair) : List Nat × List Nat := (p.1.map Fin.val, p.2.map Fin.val)

private theorem encode_injective : Function.Injective encode := by
  intro p q h
  exact Prod.ext (List.map_injective_iff.mpr Fin.val_injective (congrArg Prod.fst h))
    (List.map_injective_iff.mpr Fin.val_injective (congrArg Prod.snd h))

private theorem encoded_bal (u v : Word) :
    bal (u.map Fin.val) (v.map Fin.val) = true ↔ Equiv1 u v := by
  rw [bal_iff]
  have hcount (w : Word) (a : Fin 3) : (w.map Fin.val).count a.val = w.count a :=
    List.count_map_of_injective _ _ Fin.val_injective a
  constructor
  · rintro ⟨h0,h1,h2⟩ a
    rw [← hcount u a, ← hcount v a]
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨(hcount u 0).trans ((h 0).trans (hcount v 0).symm),
      (hcount u 1).trans ((h 1).trans (hcount v 1).symm),
      (hcount u 2).trans ((h 2).trans (hcount v 2).symm)⟩

private theorem splitAux_encode (u v pu pv : Word)
    (hlen : u.length = v.length)
    (hb : Equiv1 (pu ++ u) (pv ++ v))
    (hg : (pu = [] ∧ pv = []) ∨ ¬ Equiv1 pu pv) :
    splitAux u.length (u.map Fin.val) (v.map Fin.val) (pu.map Fin.val) (pv.map Fin.val) =
        (redAux pu pv u v).map encode := by
  induction u generalizing v pu pv with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst hv
    have he : Equiv1 pu pv := by simpa using hb
    obtain ⟨rfl,rfl⟩ := hg.resolve_right (not_not_intro he)
    rfl
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hl : u.length = v.length := by simpa using hlen
      have e1 : pu.map Fin.val ++ [a.val] = (pu ++ [a]).map Fin.val := by simp
      have e2 : pv.map Fin.val ++ [b.val] = (pv ++ [b]).map Fin.val := by simp
      have hbal : Equiv1 ((pu ++ [a]) ++ u) ((pv ++ [b]) ++ v) := by simpa using hb
      simp only [List.length_cons, List.map_cons, splitAux, redAux_cons_cons, e1, e2]
      by_cases hc : Equiv1 (pu ++ [a]) (pv ++ [b])
      · rw [ite_eq_left ((encoded_bal _ _).mpr hc), ite_eq_left (equiv1_iff_perm.mp hc)]
        have he := ih v [] [] hl (by simpa using equiv1_cancel hc hbal) (Or.inl ⟨rfl,rfl⟩)
        simp only [List.map_nil] at he
        rw [he]
        rfl
      · rw [ite_eq_right (fun ht => hc ((encoded_bal _ _).mp ht)), ite_eq_right (fun ht => hc (equiv1_iff_perm.mpr ht))]
        exact ih v (pu ++ [a]) (pv ++ [b]) hl hbal (Or.inr hc)

theorem split_encode {u v : Word} (hb : Equiv1 u v) :
    split (u.map Fin.val, v.map Fin.val) = (red u v).map encode := by
  rw [split_spec]
  simp only [List.length_map, red]
  exact splitAux_encode u v [] [] hb.length_eq (by simpa using hb) (Or.inl ⟨rfl,rfl⟩)

theorem children_two_encode (k : Nat) {T : Pair} (hT : IsBlock T) :
    Psc.BetaFamilyBalancedPairs.children k (encode T) =
      (descR (substitution k) 2 T).map encode := by
  rw [descR_of_isBlock _ _ hT]
  unfold Psc.BetaFamilyBalancedPairs.children encode
  rw [← img_val, ← img_val]
  exact split_encode (equiv1_iterate_subst _ _ hT.2.1)

private theorem descendant_block (k n : Nat) {T U : Pair} (hT : IsBlock T)
    (h : U ∈ descR (substitution k) n T) : IsBlock U := by
  rw [descR_of_isBlock _ _ hT] at h
  exact red_isBlock (equiv1_iterate_subst _ _ hT.2.1) _ h

private theorem productive_of_encoded_reach (k : Nat) {q : List Nat × List Nat}
    (h : Reach k q) : ∀ T : Pair, IsBlock T → encode T = q → Productive (substitution k) T := by
  induction h with
  | coin hq =>
    intro T _ he
    have h : T.1 = T.2 := List.map_injective_iff.mpr Fin.val_injective (by
      change (encode T).1 = (encode T).2
      rwa [he])
    exact ⟨T, .refl, h⟩
  | step hc _ ih =>
    intro T hT he
    rw [← he, children_two_encode k hT] at hc
    obtain ⟨U, hU, henc⟩ := List.mem_map.mp hc
    obtain ⟨V, hUV, hV⟩ := ih U (descendant_block k 2 hT hU) henc
    exact Psc.TerminationFactors.productive_of_full_child_path
      (((reflTransGen_iff_mem_descR _).2 ⟨2,hU⟩).trans (hUV.lift id fun _ _ h => h.2)) hV

/-- A finite square certificate containing the encoded actual seed proves
termination of the original substitution. One-step children of the square
carrier are included separately: every two-step edge returns to it. -/
theorem terminates_of_square_certificate (k : Nat)
    {S : Pair} (hS : IsBlock S) {seed : List Nat × List Nat}
    {G : List (List Nat × List Nat)} (hG : Certificate k seed G) (hs : encode S ∈ G) :
    TerminatesWithCoincidence (substitution k) S := by
  let E : Set Pair := {T | IsBlock T ∧ encode T ∈ G}
  let O : Set Pair := ⋃ T ∈ E, {U | Child (substitution k) T U}
  have hE : E.Finite := ((G.toFinset.finite_toSet).preimage encode_injective.injOn).subset
    (by intro T hT; simpa using hT.2)
  have hO : O.Finite := hE.biUnion fun T _ => by
    change {U | U ∈ red (subst (substitution k) T.1) (subst (substitution k) T.2)}.Finite
    simpa using (red (subst (substitution k) T.1) (subst (substitution k) T.2)).toFinset.finite_toSet
  have closed : ∀ T ∈ E ∪ O, ∀ U, Child (substitution k) T U → U ∈ E ∪ O := by
    intro T hT U hTU
    rcases hT with hT | hT
    · exact Or.inr (Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨hT,hTU⟩⟩)
    · obtain ⟨V,hV⟩ := Set.mem_iUnion.1 hT
      obtain ⟨hVE,hVT⟩ := Set.mem_iUnion.1 hV
      have h2 : U ∈ descR (substitution k) 2 V :=
        (mem_descR_succ _).2 ⟨T,hVT,(mem_descR_succ _).2 ⟨U,hTU,by simp [descR]⟩⟩
      have hU : encode U ∈ Psc.BetaFamilyBalancedPairs.children k (encode V) := by
        rw [children_two_encode k hVE.1]
        exact List.mem_map_of_mem h2
      exact Or.inl ⟨descendant_block k 2 hVE.1 h2,hG.closed _ hVE.2 _ hU⟩
  have contained : ∀ T, Relation.ReflTransGen (ChildNC (substitution k)) S T → T ∈ E ∪ O := by
    intro T hT
    induction hT with
    | refl => exact Or.inl ⟨hS,hs⟩
    | tail _ edge ih => exact closed _ ih _ edge.2
  refine ⟨(hE.union hO).subset contained, ?_⟩
  intro T hT
  rcases contained T hT with he | ho
  · exact productive_of_encoded_reach k (hG.coincidence _ he.2) T he.1 rfl
  · obtain ⟨V,hV⟩ := Set.mem_iUnion.1 ho
    obtain ⟨hVE,hVT⟩ := Set.mem_iUnion.1 hV
    have hB := red_isBlock (equiv1_subst (substitution k) hVE.1.2.1) T hVT
    have hn : subst (substitution k) T.1 ≠ [] := by
      cases ht : T.1 with
      | nil => exact False.elim (hB.1 ht)
      | cons a w =>
        fin_cases a <;> simp [Psc.Incidence.subst_cons, substitution]
    obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ (red_ne_nil hn
      (equiv1_subst (substitution k) hB.2.1).length_eq)
    have h2 : U ∈ descR (substitution k) 2 V :=
      (mem_descR_succ _).2 ⟨T,hVT,(mem_descR_succ _).2 ⟨U,hU,by simp [descR]⟩⟩
    have henc : encode U ∈ Psc.BetaFamilyBalancedPairs.children k (encode V) := by
      rw [children_two_encode k hVE.1]
      exact List.mem_map_of_mem h2
    obtain ⟨W,hUW,hW⟩ := productive_of_encoded_reach k
      (hG.coincidence _ (hG.closed _ hVE.2 _ henc)) U (descendant_block k 2 hVE.1 h2) rfl
    exact Psc.TerminationFactors.productive_of_full_child_path
      ((Relation.ReflTransGen.single hU).trans (hUW.lift id fun _ _ h => h.2)) hW

end Psc.ParameterFamilyKOne

#print axioms Psc.ParameterFamilyKOne.terminates_of_square_certificate
