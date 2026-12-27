import G112256Geometry
namespace Q7Direct.G112256.Missing

theorem even4_delivery4242232 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery4242233 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery4242234 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery42422312 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery42422313 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery42422314 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery42422311442 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=58 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery42422311443 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=58 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) ↔ False) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery42422311444 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=58 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery424223114412 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=58 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=38 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery424223114413 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=58 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=38 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) ↔ False) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

theorem even4_delivery424223114414 : ∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) → ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=58 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=33 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=10 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=34 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=38 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) ↔ True) →
False := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact (Q7Direct.G112256.geometry z inj adj a b c d e len hb hc hd sh he).elim

end Q7Direct.G112256.Missing
