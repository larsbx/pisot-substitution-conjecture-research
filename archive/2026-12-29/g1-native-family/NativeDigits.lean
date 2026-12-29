import PscVerif.OccurrenceTransport
import Words
import Mathlib.Tactic.FinCases

namespace Psc.G1Family
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants Psc.OccurrenceTransport

def sigma (k : ℕ) (a : Fin 3) : Word :=
  if a = 0 then [1] else if a = 1 then 0 :: List.replicate k 1 ++ [2] else [0,0,1]

theorem image_map (k : ℕ) (a : Fin 3) :
    (sigma k a).map Fin.val = Family.word k a.val := by
  fin_cases a <;> simp [sigma, Family.word, List.map_replicate]

def address (u : Word) (a : Fin 3) : Family.Mark :=
  ⟨a.val, u.count 0, u.count 1, u.count 2⟩

theorem address_cons (u : Word) (a b : Fin 3) :
    address (b::u) a = Family.advance (address u a) b.val := by
  fin_cases b <;> simp [address, Family.advance]

theorem addresses (w : Word) (m : Family.Mark) :
    m ∈ Family.marks (w.map Fin.val) ↔ ∃ r : Mark w, address r.before r.letter = m := by
  constructor
  · induction w generalizing m with
    | nil => simp [Family.marks]
    | cons b w ih =>
      rw [List.map_cons,Family.marks,List.mem_cons,List.mem_map]
      rintro (rfl|⟨m',hm',rfl⟩)
      · exact ⟨⟨[],b,w,rfl⟩,by simp [address, Family.letter]⟩
      obtain ⟨r,he⟩ := ih m' hm'
      refine ⟨⟨b::r.before,r.letter,r.after,by simp [← r.split]⟩,?_⟩
      exact (address_cons _ _ _).trans (congrArg (fun t => Family.advance t b.val) he)
  · rintro ⟨⟨u,a,v,rfl⟩,rfl⟩
    change address u a ∈ Family.marks ((u ++ a::v).map Fin.val)
    induction u with
    | nil => simp [Family.marks,address,Family.letter]
    | cons b u ih =>
      rw [List.cons_append,List.map_cons,Family.marks,List.mem_cons,List.mem_map]
      exact .inr ⟨_,ih,(address_cons _ _ _).symm⟩

def code (p : Packet) : Family.P := ⟨p.top.val,p.bottom.val,p.delta 0,p.delta 1,p.delta 2⟩

theorem code_injective : Function.Injective code := by
  rintro ⟨a,b,d⟩ ⟨c,e,f⟩ h
  simp only [code,Family.P.mk.injEq] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have ha := Fin.ext h1
  have hb := Fin.ext h2
  have hd : d = f := by funext i; fin_cases i <;> assumption
  rw [ha,hb,hd]

theorem code_diag (p : Packet) : (code p).diag = true ↔ p.Diagonal := by
  simp only [code, Family.P.diag, Family.P.zero, Bool.and_eq_true_iff, beq_iff_eq,
    Packet.Diagonal]
  constructor
  · rintro ⟨h,⟨h1,h2⟩,h3⟩
    exact ⟨Fin.ext h,by funext i; fin_cases i <;> assumption⟩
  · rintro ⟨he,hz⟩
    simp [he,hz]

theorem incidence_action (k : ℕ) (d : Fin 3 → ℤ) :
    let v := Matrix.mulVec (incidenceZ (sigma k)) d
    v 0 = d 1 + 2*d 2 ∧ v 1 = d 0 + k*d 1 + d 2 ∧ v 2 = d 1 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,incidenceZ,inc,sigma,
    List.count_replicate]

theorem step_code (k : ℕ) (p : Packet) (u v : Word) (a b : Fin 3) :
    code ⟨a,b,Matrix.mulVec (incidenceZ (sigma k)) p.delta + OccurrenceTransport.residual u v⟩ =
      Family.move k (code p) (address u a) (address v b) := by
  obtain ⟨h0,h1,h2⟩ := incidence_action k p.delta
  simp [code,Family.move,Family.offset,address,OccurrenceTransport.residual,parikhZ,h0,h1,h2,sub_eq_add_neg,add_assoc]

theorem digit_iff (k : ℕ) (p : Packet) (t : Family.P) :
    t ∈ Family.literal k (code p) ↔ ∃ q, DigitStep (sigma k) p q ∧ code q = t := by
  simp only [Family.literal, Family.productMap, List.mem_flatMap,List.mem_map]
  change (∃ m ∈ Family.marks (Family.word k p.top.val),
      ∃ n ∈ Family.marks (Family.word k p.bottom.val), Family.move k (code p) m n = t) ↔ _
  rw [← image_map,← image_map]
  constructor
  · rintro ⟨m,hm,n,hn,he⟩
    obtain ⟨u,rfl⟩ := (addresses _ _).mp hm
    obtain ⟨v,rfl⟩ := (addresses _ _).mp hn
    exact ⟨_,⟨u,v,rfl⟩,(step_code _ _ _ _ _ _).trans he⟩
  · rintro ⟨_,⟨u,v,rfl⟩,rfl⟩
    exact ⟨_,(addresses _ _).mpr ⟨u,rfl⟩,_,(addresses _ _).mpr ⟨v,rfl⟩,
      (step_code _ _ _ _ _ _).symm⟩
end Psc.G1Family
