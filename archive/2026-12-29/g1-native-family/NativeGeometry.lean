import NativeDigits
import Root
namespace Psc.G1Family
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport

noncomputable def lengths (x : ℝ) (a : Fin 3) : ℝ := if a = 0 then x else if a = 1 then x^2 else x+2

theorem positive {k : ℕ} {x : ℝ} (hx : Root k x) (a : Fin 3) : 0 < lengths x a := by
  have h := hx.1
  fin_cases a <;> norm_num [lengths] <;> nlinarith

theorem scaling {k : ℕ} {x : ℝ} (hx : Root k x) (a : Fin 3) :
    physicalLength (lengths x) (sigma k a) = x * lengths x a := by
  have he := hx.2.1
  unfold cubic at he
  fin_cases a <;> norm_num [physicalLength,dotProduct,Fin.sum_univ_three,
    lengths,sigma,List.count_cons,List.count_replicate] <;> linarith

theorem primitive {k : ℕ} (hk : 1 ≤ k) (a b : Fin 3) :
    0 < (inc (sigma k) ^ 2) a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_three,inc,sigma,List.count_cons,
      List.count_replicate] <;> omega

theorem margins (x : ℝ) (p : Packet) :
    Family.value (Family.left (code p)) x =
      lengths x p.top + offset (lengths x) p.delta ∧
    Family.value (Family.right (code p)) x =
      lengths x p.bottom - offset (lengths x) p.delta := by
  rcases p with ⟨a,b,d⟩
  constructor
  · fin_cases a <;> norm_num [Family.value, Family.left, Family.margin, code, offset,
      dotProduct, Fin.sum_univ_three,lengths] <;> ring
  · fin_cases b <;> norm_num [Family.value, Family.right, Family.margin, code, offset,
      dotProduct, Fin.sum_univ_three,lengths] <;> ring

theorem overlap {k : ℕ} {x : ℝ} (hx : Root k x) (p : Packet) :
    Family.Overlap x (code p) ↔ p.Interior (lengths x) := by
  rw [Family.Overlap,(margins x p).1,(margins x p).2,Packet.interior_iff_bounds _ (positive hx)]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem seed_marks {T : WordPair} (hT : T ∈ (seeds : Finset WordPair))
    (m : Mark T.1) (n : Mark T.2) :
    code (MarkedPair.mk T m n).packet ∈ Family.seedMarks := by
  obtain ⟨a,b,hab,rfl⟩ := mem_seeds.mp hT
  have h1 : a.val ∈ [0,1,2] := by simp; omega
  have h2 : b.val ∈ [0,1,2] := by simp; omega
  have hn : (a.val == b.val) = false := beq_eq_false_iff_ne.mpr (fun h => hab (Fin.ext h))
  apply List.mem_flatMap.mpr
  refine ⟨a.val,h1,List.mem_flatMap.mpr ⟨b.val,h2,?_⟩⟩
  simp only [hn,Bool.false_eq_true,ite_false,Family.productMap,List.mem_flatMap,List.mem_map]
  refine ⟨address m.before m.letter,(addresses [a,b] _).mpr ⟨m,rfl⟩,
    address n.before n.letter,(addresses [b,a] _).mpr ⟨n,rfl⟩,?_⟩
  simp [code,MarkedPair.packet,Family.offset,address,OccurrenceTransport.residual,parikhZ]

end Psc.G1Family
