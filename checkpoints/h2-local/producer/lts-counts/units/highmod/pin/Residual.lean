import Repeated
import Distinct

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩

-- A same-color triple has at most 15 neighboring columns. A single
-- intersecting pair saves at most two of the eighteen incidences.
theorem Sheet.fork (h : Sheet p k w d) (lo : 5 ≤ k) (hi : k ≤ 6) : Fork p := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,o1,o2⟩ := triple d h.distinct (h.size.symm ▸ lo) odd6
  have cut := h.cut [a,b,c] (by simp [List.subset_def,ha,hb,hc]) (odd6 a) (by simp [← o1,← o2])
  change cube.countP (near [a,b,c]) ≤ 6 + (13+k)/2 at cut
  obtain ⟨u,pu,eu⟩ := h.port a ha
  obtain ⟨v,pv,ev⟩ := h.port b hb
  obtain ⟨z,pz,ez⟩ := h.port c hc
  have la : a < 64 := eu ▸ pack_lt u
  have lb : b < 64 := ev ▸ pack_lt v
  have lc : c < 64 := ez ▸ pack_lt z
  have sum := coverBound a b c
  rw [six a la,six b lb,six c lc] at sum
  have t1 : overlap a b ≤ 2 := two a b la lb ab
  have t2 : overlap a c ≤ 2 := two a c la lc ac
  have t3 : overlap b c ≤ 2 := two b c lb lc bc
  have fork : (0 < overlap a b ∧ 0 < overlap a c) ∨
      (0 < overlap a b ∧ 0 < overlap b c) ∨
      (0 < overlap a c ∧ 0 < overlap b c) := by omega
  have uv := liftNear u v a b eu ev ab
  have uz := liftNear u z a c eu ez ac
  have vz := liftNear v z b c ev ez bc
  rcases fork with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact ⟨u,v,z,pu,pv,pz,uv l,uz r,fun e => bc (ev.symm.trans ((congrArg pack e).trans ez))⟩
  · exact ⟨v,u,z,pv,pu,pz,(uv l).symm,vz r,fun e => ac (eu.symm.trans ((congrArg pack e).trans ez))⟩
  · exact ⟨z,u,v,pz,pu,pv,(uz l).symm,(vz r).symm,fun e => ab (eu.symm.trans ((congrArg pack e).trans ev))⟩
end Wedge

namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]

theorem forceFork (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) = 5 ∨ jumps (List.ofFn s) = 6) :
    Fork (fun i => (s i,q i)) := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  exact h.fork (by omega) (by omega)

end Wedge


theorem fiveNoFork : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3 := by
  intro s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun noFork => noFork.2 (Wedge.forceFork s q inj adj (Or.inl h))
#oma_guard proof fiveNoFork OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3
#print axioms fiveNoFork

theorem sixNoFork : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun noFork => noFork.2 (Wedge.forceFork s q inj adj (Or.inr h))
#oma_guard proof sixNoFork OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3
#print axioms sixNoFork


namespace Wedge

private theorem commonPos {a b x : Nat} (hx : x ∈ cube)
    (ha : adjacent a x) (hb : adjacent b x) : 0 < overlap a b := by
  rw [overlap,List.countP_eq_length_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩)

-- If two subfamilies occupy disjoint neighborhoods, both contribute
-- their whole count to any larger family.
private theorem separatedSum (s t d : List Nat) (sd : s ⊆ d) (td : t ⊆ d)
    (sep : ∀ a ∈ s, ∀ b ∈ t, 0 < overlap a b → False) :
    cube.countP (near s) + cube.countP (near t) ≤ cube.countP (near d) := by
  have inc (u : List Nat) (sub : u ⊆ d) (x : Nat) (yes : near u x) : near d x := by
    obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨a,sub ha,hit⟩
  have both (x : Nat) (hx : x ∈ cube) (y : near s x) (z : near t x) : False := by
    obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp y
    obtain ⟨b,hb,hit'⟩ := List.any_eq_true.mp z
    exact sep a ha b hb (commonPos hx hit hit')
  suffices aux : ∀ l : List Nat, l ⊆ cube →
      l.countP (near s) + l.countP (near t) ≤ l.countP (near d) from
    aux cube (fun _ h => h)
  intro l
  induction l with
  | nil => intro; simp
  | cons x xs ih =>
    intro sub
    have rec' := ih (fun u hu => sub (List.mem_cons_of_mem x hu))
    have hx := sub (List.mem_cons_self (a := x) (l := xs))
    simp only [List.countP_cons]
    cases y : near s x <;> cases z : near t x
    · simp; omega
    · rw [inc t td x z]; simp; omega
    · rw [inc s sd x y]; simp; omega
    · exact (both x hx y z).elim

private theorem pairSize (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    10 ≤ cube.countP (near [a,b]) := by
  have sum : cube.countP (adjacent a) + cube.countP (adjacent b) =
      cube.countP (near [a,b]) + overlap a b := by
    unfold overlap
    generalize cube = l
    induction l with
    | nil => simp
    | cons x xs ih =>
      have eq : near [a,b] x = (adjacent a x || adjacent b x) := by simp [near]
      simp only [List.countP_cons,eq]
      cases adjacent a x <;> cases adjacent b x <;> simp <;> omega
  rw [six a ha,six b hb] at sum
  have small : overlap a b ≤ 2 := two a b ha hb ab
  omega

-- A matching partitions into singletons and pairs, contributing six
-- and at least ten neighboring columns respectively.
set_option maxHeartbeats 1000000 in
theorem matching (d : List Nat) (nd : d.Nodup) (lt : ∀ x ∈ d, x < 64)
    (uniq : ∀ a ∈ d, ∀ b ∈ d, ∀ c ∈ d, a ≠ b → a ≠ c →
       0 < overlap a b → 0 < overlap a c → b = c) :
    5 * d.length ≤ cube.countP (near d) := by
  suffices aux : ∀ n, d.length ≤ n → 5 * d.length ≤ cube.countP (near d) from
    aux d.length (Nat.le_refl _)
  intro n
  induction n generalizing d with
  | zero => intro h; omega
  | succ n ih =>
    intro len
    cases d with
    | nil => simp
    | cons a t =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
      have atail : t ⊆ a::t := fun _ h => List.mem_cons_of_mem _ h
      have ma : a ∈ a::t := by simp
      have ne (x) (hx : x ∈ t) : a ≠ x := fun e => na (e ▸ hx)
      have bound (r : List Nat) (sub : r ⊆ t) (rn : r.Nodup) :
          5 * r.length ≤ cube.countP (near r) := by
        have rs := rn.length_le_of_subset sub
        apply ih r rn (fun x hx => lt x (atail (sub hx)))
        · exact fun x hx y hy z hz => uniq x (atail (sub hx)) y (atail (sub hy)) z (atail (sub hz))
        · rw [List.length_cons] at len; omega
      by_cases existsPair : ∃ b ∈ t, 0 < overlap a b
      · obtain ⟨b,hb,pos⟩ := existsPair
        have mb := atail hb
        have rev : 0 < overlap b a := by
          simpa only [overlap,Bool.and_comm] using pos
        have sub : [a,b] ⊆ a::t := by
          intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl
          · exact ma
          · exact mb
        have sep := separatedSum [a,b] (t.erase b) (a::t) sub
          (fun _ hx => atail (List.mem_of_mem_erase hx)) (by
            intro x hx y hy xy
            obtain ⟨ny,yt⟩ := nt.mem_erase_iff.mp hy
            have my := atail yt
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            rcases hx with hx|hx <;> rw [hx] at xy
            · exact ny (uniq a ma y my b mb (ne y yt) (ne b hb) xy pos)
            · exact ne y yt (uniq b mb a ma y my (ne b hb).symm ny.symm rev xy))
        have bi := bound (t.erase b) List.erase_subset (nt.erase b)
        have card := pairSize a b (lt a ma) (lt b mb) (ne b hb)
        rw [List.length_erase_of_mem hb] at bi
        rw [List.length_cons]
        omega
      · have single : [a] ⊆ a::t := by simp
        have sep := separatedSum [a] t (a::t) single atail (by
          intro x hx b hb pos
          rw [List.mem_singleton.mp hx] at pos
          exact existsPair ⟨b,hb,pos⟩)
        have same : near [a] = adjacent a := by funext x; simp [near]
        rw [same,six a (lt a ma)] at sep
        have bi := bound t (fun _ h => h) nt
        rw [List.length_cons]
        omega
end Wedge

namespace Wedge

def swap (a i : Fin 7) : Fin 7 := if i = 0 then a else if i = a then 0 else i

def pathAt (p : Fin 52 → Word 7) (a : Fin 7) : Path :=
  fun i => (p i a, fun j => p i (swap a j.succ))

theorem swapTwice (a i : Fin 7) : swap a (swap a i) = i := by
  by_cases h : i = 0
  · subst i
    by_cases e : a = 0 <;> simp [swap,e]
  by_cases e : i = a <;> simp [swap,h,e]

theorem swapAdj (x y : Word 7) (a : Fin 7) :
    wordAdj x y ↔ wordAdj (fun i => x (swap a i)) (fun i => y (swap a i)) := by
  constructor
  · rintro ⟨i,ne,eq⟩
    refine ⟨swap a i, ?_, fun j h => eq (swap a j) ?_⟩
    · simpa only [swapTwice] using ne
    · exact fun e => h ((swapTwice a j).symm.trans (congrArg (swap a) e))
  · rintro ⟨i,ne,eq⟩
    refine ⟨swap a i,ne,fun j h => ?_⟩
    have g := eq (swap a j) (fun e => h ((swapTwice a j).symm.trans (congrArg (swap a) e)))
    simpa only [swapTwice] using g

theorem adjAtZero (x y : Word 7) :
    wordAdj x y ↔ (x 0 = y 0 ∧ wordAdj (fun i : Fin 6 => x i.succ) (fun i => y i.succ)) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem goodAt {p : Fin 52 → Word 7}
    (ord : Function.Injective p ∧ ∀ i j, wordAdj (p i) (p j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val) (a : Fin 7) : Good (pathAt p a) := by
  constructor
  · intro i j e
    apply ord.1
    have t (b) : p i (swap a b) = p j (swap a b) := by
      refine Fin.cases ?_ (fun l => ?_) b
      · exact congrArg Prod.fst e
      · exact congrFun (congrArg Prod.snd e) l
    funext b
    simpa only [swapTwice] using t (swap a b)
  · intro i j
    exact ((swapAdj (p i) (p j) a).trans (adjAtZero _ _)).symm.trans (ord.2 i j)

theorem bitChangesAt {n : Nat} (p : Fin (n+1) → Word 7) (a : Fin 7) :
    changes (p 0 a) (List.ofFn (fun i : Fin n => p i.succ a)) =
      (List.ofFn (fun i : Fin n => (p i.castSucc, p i.succ))).countP (fun t => t.1 a != t.2 a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, changes, List.countP_cons]
    change (if p 0 a = p (Fin.succ 0) a then 0 else 1) +
        changes (p (Fin.succ 0) a) (List.ofFn fun i : Fin n => p i.succ.succ a) = _
    rw [ih (fun i => p i.succ)]
    simp [Nat.add_comm] <;> rfl

theorem countAt (p : Fin 52 → Word 7) (a : Fin 7) :
    changes (pathAt p a 0).1 (tailSides (pathAt p a) 0 51 rfl) =
      (List.ofFn (fun i : Fin 51 => (p i.castSucc,p i.succ))).countP (fun t => t.1 a != t.2 a) := by
  rw [← bitChangesAt]
  apply congrArg (changes (p 0 a))
  unfold tailSides
  apply congrArg List.ofFn
  funext i
  apply congrArg (fun j => p j a)
  exact Fin.ext (by simp)

end Wedge

namespace Wedge

variable {p : Path} {k : Nat} {w d : List Nat}

-- Without a fork, intersecting neighborhood pairs form a matching.
-- Each pair contributes at least ten distinct columns. An isolated
-- port contributes six. The entire sheet has only 12+k empty columns.
theorem Sheet.forkLarge (h : Sheet p k w d) (lo : 7 ≤ k) : Fork p := by
  apply Classical.byContradiction
  intro nf
  have bd : ∀ x ∈ d, x < 64 := by
    intro x hx
    obtain ⟨u,_,eq⟩ := h.port x hx
    exact eq ▸ pack_lt u
  have lower : 5 * d.length ≤ cube.countP (near d) := by
    apply matching d h.distinct bd
    intro a ha b hb c hc ab ac uv uz
    obtain ⟨u,pu,eu⟩ := h.port a ha
    obtain ⟨v,pv,ev⟩ := h.port b hb
    obtain ⟨z,pz,ez⟩ := h.port c hc
    apply Classical.byContradiction
    intro bc
    exact nf ⟨u,v,z,pu,pv,pz,liftNear u v a b eu ev ab uv,liftNear u z a c eu ez ac uz,
      fun e => bc (ev.symm.trans ((congrArg pack e).trans ez))⟩
  have partitioned := h.split (near d)
  have occupied := h.union d (fun _ hx => hx)
  have empty := List.countP_le_length (l := emptyCols w) (p := near d)
  have area := h.capacity.1
  have count := h.size
  omega

-- Valid on an arbitrary axis. The small-count and large-count proofs
-- meet at seven without transferring the 9-hole bound to that case.
theorem forkAt {v : Fin 52 → Word 7}
    (ord : Function.Injective v ∧ ∀ i j, wordAdj (v i) (v j) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (a : Fin 7)
    (count : 5 ≤ (List.ofFn (fun i : Fin 51 => (v i.castSucc,v i.succ))).countP
      (fun t => t.1 a != t.2 a)) : Fork (pathAt v a) := by
  rw [← countAt] at count
  obtain ⟨l,r,h⟩ := projection (pathAt v a) (goodAt ord a)
  rcases Nat.lt_or_ge (changes (pathAt v a 0).1 (tailSides (pathAt v a) 0 51 rfl)) 7 with low|high
  · exact h.fork count (by omega)
  · exact h.forkLarge high

end Wedge

theorem repeatedMissing : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨p,ord,_,counts,_,missing⟩
  apply missing
  intro a
  apply Wedge.forkAt (v := p) ord a
  rw [counts]
  split <;> decide
#oma_guard proof repeatedMissing OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1
#print axioms repeatedMissing

theorem distinctMissing : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨p,ord,_,counts,_,missing⟩
  apply missing
  intro a
  apply Wedge.forkAt (v := p) ord a
  rw [counts]
  split <;> decide
#oma_guard proof distinctMissing OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1
#print axioms distinctMissing

theorem highWithForks
    (fiveTriangle : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1)
    (fiveFork : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2)
    (sixTriangle : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1)
    (sixFork : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2)
    (sevenRepeated : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2)
    (sevenDistinct : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.main
    (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.main fiveTriangle fiveFork fiveNoFork)
    (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.main sixTriangle sixFork sixNoFork)
    (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.main
      (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.main repeatedMissing sevenRepeated)
      (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.main distinctMissing sevenDistinct))

#oma_guard reduction highWithForks OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2
#check highWithForks
#print axioms highWithForks
