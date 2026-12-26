import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,40,48] : List Nat)) → ((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,40,48] : List Nat)) → ((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ True) →
False
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,40,48] : List Nat)) → ((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,40,48] : List Nat)) → ((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=21 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro A B C D z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  by_cases e0 : ∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1
  · by_cases e1 : ∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1
    · exact D z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (by simp [e0]) (by simp [e1])
    · exact C z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (by simp [e0]) (by simp [e1])
  · by_cases e1 : ∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1
    · exact B z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (by simp [e0]) (by simp [e1])
    · exact A z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (by simp [e0]) (by simp [e1])
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
