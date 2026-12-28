import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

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


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩


end Wedge
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold CertH5.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114910844559503)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619751945))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64324987412501))) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)))) (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926090784102505085681668))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087))) (.fork (leaf 43435743043599) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232775720983) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722499121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 140204444672231))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833451)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768221) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (leaf 4243805)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4538781) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4538783) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 4555263) (leaf 4424193)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f90f3c4e326119215d51e608576c3bb61ecb04e5822ac12360a4904d4856d246931f2b05ed8b526149217b10ec949526141a1ddd1d044a5262cda3c4919248d92474920a3e9b24c2004678215809d24c7db413bd2a49946087eb2649308cd1124cba4419353c4996f88bfc258931e7d0abe875f416fa177d0fbe8abc44ca237910624829245d120801046483404451209a910c482ecc18761ecb0f0d8e14243131e7d0541881c25d130801046489a262b020a910b488e74265131f45067248a2610020d01057889fc269130b3b065d85cec1576176704cb8eb027e1331091e04876cc18261edb0aed8232c3d960c6b0675825ac3cf231d09c84c7e9c14ce2f109884c2004176624090b1d82f043b9623f09d04c5fb478e2086713a08e70278130c3b0f658576c7da1240985d98760c10760acb056d4802613aa16d118e84bfc61a6e1f6d0f5b49fc6119230d10be44afc6119a31e1048948fc615560a489ef8c2b2c3b352df184b68b54463c208cc9cf8cd9445da129f1867582a1263e308cb0f6d487c63fb6163b04658772c2d560aab1c784abc6100208c90b40822c41962088f0f478c8c271e3295105244a3c63cfa1e830b4182ecc5ee32b1104894ddc61a360c0c93b8c76cc15861fdb046585b6a46e30ad906904f5c63bba1d9d1ab8c300448c20abb065d87d043ca2173104bd82dec2e761ebb0b4b8339c50c12271845d823ea78e324610bf68d1c615760a669238c2c9415c938718ec982eca50e339a10ebd4c1c62d420c849038c575418261edb0eed8232c139616ab048d8a5442b693db1862a85f225b6317310f34855ec11760c0694d8c5fcc3fba21b18be682ab27d630c730afd87fec2e7615bb05cb8765c500217f30fee8222a696308d30ed98f444414128b19f30855ea61633bd10b55482c62de217c89f98c2aec19752f31846487aac10d617c90bd885d626663280105ba48cc6159608eb0ffc4b4c66ca21fdb04658e4c619d615d505424c4c67ca21f4a9098c79f416261e8f05d9881443fb608cb0fa54c8c646a208489118ca54418913c318ba98262a58631581057885f2248630c131c18c576c3d960c3b1b28480c616d20a849fe8c56043de20bb10be449f463e963bd184658d74257a335d1046585aac52a2299106244d7463db60c1292e8ca644149139d18aea8bb4253a30d6306094c7462d0a08d3045c4fb4673221e7c9768c79f4150a0ceb05758232c15961edb0fed85d6c6b2134d186a887ca249a308cb06754e3463d9615db16a84c3463cfa16ab04d58232c3d961edb0fed87d6c6b2133518afc82a1246a3355113284f5463db62d5184b68784a6aa30aab0ee5858ec6ca129518464820643fd217c89f28c232c3fb636518ba9876ca4ca31e7d0f9589c443cfa0aab14c88772c1506163b05d94e146119209a91828c57542b692051840082d8411c215809bc8c79f43e9615cb04658772c3db61fdb066d8d646176625918efe8e64615060c1294c8c22ac3d9615db06094fa463d961f5a9748c7b2c2bb63cc09348c25f414861e4304454ca462af215850b02833e2592315d904ec823524923097d0fbc8570c2af130918f0d87b2c18753f1185ad877f25e230aed04f64dc4619f21d849388c77f4762308cb05ad4ac464dc20c3a9988c272c2ad52311846587f6a7a231fdb046587faa6a230c730bf18888272230b7b1bb087aec3fba3e118673859f25c230abb1b08c2fec3e5126118574878c2742317a10be84a846157616fa9908c25f43d8616c30fc54b04617420b309a08c31cc2bf61ffb0b9d856ec3f8e17670ecb82dd42cfa0a7d0fee8b98267c31de91b3082dd43fba16270b3e856ec15cd29e18fa68c7862bb61ecb064d4fb863cf2091304b589b863d9615da9d70c9d043e512ae1863982fec184e08e704cb891843e520a7d0ef4822f416ea3f618f8585fca5ec3296105ba4dd8618e6097b05bd85cec3d7615fb0b4b8339c3e5217f3045e829f252c30c350bf94c5862cfa36210b564f98611761da69730c5e2c2fe536618639822f43bd217f305ba85a5c2e761fc69630c2aec11cd3461845e85fca48c308e704cb8a1865002167c9830c5ecc3d8608729fd0c300412fa1599056b82ddc2c5e16af0bc7835141a22344112d0c55e473430abb0ac34a6861802097d0b3e85d9c3ece08e70b9d822ec157616e706338225c10e617b30f618220c15ea09f504f64828615aa15e506324bc861802097d0f8b8325c2e761ebb059d85b9c3b0e08831560856e42ef231218af0830443e813e218469831925c431df50b164d8866f821da69310c2b2c15d60c849510c5a5c6443173b0bb3488861a161ee29e10c25f417060c430439490862baa0c849c10c2824146a0be89810c2b543bca1fa49fe0c2f343f592fc18bec859e26f8308bb0fb349f06117608c69de0c5cec16761f4099e0cf7043e9523c18b558f70611961edb1e604d7061192095f0be44e7063c320b190f944c70619f616fb0b9d82aec2d2e08e71d60ca00414f92ac184be85a8c114608829e60c312c3c252cc18ba487d243c1238c184b887d0251831edb046582e6a41830acb04ed4fd062e621f2904bd89d062e7615fa9da0c77f42b020cdb0ee58572a7a8308cb0fed876ca6a830c0104be876e42b861f410b1087de27c83096305164b90610d2167c9b20c328c2ef1264184b18284a7483173b055d82cec2df61f410f0485d2268830997140088e0270830c010b7d8561c6f021f490b10855e26f030c01065d85bec3e8216090ba448e063af60bfb04738d6062e620b31053e859f42bd20a690f944fa062e760b3a9740c210c2af136818ff285c8c3cf13a81842a827942b6932818600832ec2df617490fa48582471031e710fa04a2063d0e1d870b9d87aec2bf61efb0f94830242e912b018aea85a1266031763052a828127a0309b90fa04b4061802097d056c85b64110616e70f738279c2e760abb0add825ec17f609bb05988f0063e5209d10fa04d0061ac60a049200c5d1410493801862285fe250030c730f258352c2fe5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f290afd87fec2e7615bb0fdd825ec3d0e1fc70b938579c3e2e1d9705988a00411a20a4b1f6a8879416ba175d156a8577a7dab17e30f2485b342bbe32d5156ac568c58a932d5926a82dd44f0a17650fc985eca49ab0c7306aa85c942fe60bd30bd94fd5618e608730fd982c2c2b1617f295aac292c63ca17e30ed88ce542e761fbb04bd833ec3d0e15e7059885d2411a20b5d0bae821742bbe15a30fef8b15616461f790fac87d4412da168d062287f345aa21edb046587a6c17363fc099cac57ec3c0e0ac70b4b87ca4500209690bea8ca542bd239a505ae85d742bbe096d059188252652b0c73059882fa416f608bd0f5d85fcc512b0a2706aa82dd2412b08c90468877442bd2166f042288f045aa217c90f6d8276c11960acb0675856ac482a0abb06138239c16ea0c7d05ca834942dba0ba90fb282cd4682b0bd90b42490562fc615870ef38568c2ef23fe585ec8ac025fcb1ecb061d876ca4fcb173104bd875ec2e760abb0afd85bec3e520c090ab88252253cb0a7118f2c597443cb1f491f72ca84468812ee58b6c8220a6dcb0c01059d857ec55cb1f41052887ca245cb0c010f9d8231c3e820c21041087c9251cb1ec305724c3962ca608e304454fd96187a0b750fea85fca4ecb0c3d0bf94ed9618121f2895b2c774417aa1f291eb2c255416e92d658600825f42fc60cbb0b7d8561c198e1de70fa082b643ce21f791248855e4129215a306b28d1962f060aa49232c30042d621eb106a4835142df60abb0ebd85cc24f4b0d151fd04ee9619f6173b05634ce96180228810ba4855e419f60ad91de04e6966382174894d2c20043cfa0ceb05ad877f43f46307105424ea963cfa0ba306094ca9614da1e6d05e64f2963cb21e789652c79b4182624a584ed82b2c3b360d5b0aee824b27e4b1e790f65825aa6e4b2491044149c962fba1f289d92ca78412252b258fbc892443d4608829e92c31741a1a16cc9a92c7aec19cd25258fc18220a724b17d50b8482fa2624b083d1c8848496137216d90abc4b8961802169704cb85cec1576097b065d85cc4584b1e510fa04d096100208c91b4285fa4166a25851ae282a04152216910adb8a7c411961fdb1cf84f716544217f296e2c328c110535c594a885aac3d5609ab046582b2c3d961f1b0f6d87f6c2f361f5b0ed982ecc7da208010f3e8304c17460c8b0ba98f30415161f530efe859b42fbe1f75047a833d43b3e083f051f878fc2e7e174d04ef85e746c893e45853e8b9163e7a1f289b22c31cc3ec61ddf0536823441a8a17110598825ec16f6173b0f5d85a5c19ce28010bf987f742cf92785863985f543faa33858f9485fcc3ff615bb0ecb4d6162e76169692c2c20043cfa16990f4c87d5c52a226210f554da1610021e7d1642878042e021f7d057e8e2e2590b1e7d12028f8144a0a37f90fd1875f411fa0c131ddc87b6c2bb608cb0f65822ac18920a4905d888ee24a0b0801050083404589224311c5c4f816100208c90f3e82e8c6ff20a910b48828041a022c4916988e2e2480b08010f3e87dd412021f010bbe833f44d3137f9840088d4418920a4910fc82ec458923bb91898856043d4209a10ba989dc243f3227919bc8abe440e136f985028304c75f320c104754abe6100208c90f3e878d46162243113e885f2445120b690ac085be42f823f090efe8304c63e20b5a99bcc358c2bf208c90f3e8d1e4119616ab067582d6c127617c90efe8275416d21f690b428230c1315227999dc891e457723479850d8c14248f31e7d0b0588ee411960bdb0fed82ecc2f8a27b985418764a777331b91df44aee6119623b899dccef44477308c90b55833ac2f9209d510184e6e610021e8115784c6e6100217010f80879cc10021e7d0efe88d442eb60c49056587a8415420aeb15804e2e610021e7d191c87dd452723be90b4c87a6419ae1d77061782abc3d5e15af0fd78eb6443b23e38949cc200411920c811e4c4f8e610021e7d1df485a643d322198951cccf64122532398400879f44d3216990f4c87d5c19ae1d77061782abc3d5e15af0fd78eb6443b2219895ecc304c67b3233104ed48f663e8e08c70b9d822ec2bf6169704138e704666121d98464878d413520a49172c87caa75b308c91bac82ecc3fb6163b04658772c2d560ceb055585f24189209d505b4822126eb308c90b498e56414921f2b046585aac19d617c904ea8321272b31db110cc82e543c6a2659172cc232c19d60c84932cc7b6c11920c7306458304c190a1e630fb182bac2e5e0acb1f5887aac738217c904b487ca4107a0d510f348201c2c0e173b0add85a5c10ae280118ccc222c2fe521998aea856d4190a24d1050d49a66100208c914a48926415023c99854885a442b6e39d0924cc200411921e7d1df4823d44bd2174d0f8d8226c19360a9b0b4d8232c15961ecb04e58772c2d560c6b067585f6c3c3615db0655828ec3ad60c490524876cc17662fe90be48275416d215b518e88304c3bf21e7897f4c5ec43b26080b06094efa610021e7d0ac087d2c6f2208cb05d18d7424bd308010f3e823d419ea1e370bfb8767c107e0a3f0f1f85cfc13be3bc9189485a4c4ad22b690aea883a461d30c550ada483a62c361e1b056587b2c2fb608ab16a44ada610160c5d12e8876c44a9235698f368777a4ad315d504648a6a411961f2b0f358286c3db61fdb0624856d418261db305458234c3ea61df90afc879e44f521ecb04d585bac6f5339290be449ea61192172b0b3587fc411720b69064287bac3b961f9b05364a6a6119216ab0635833ac2f9230a910388304c57a215db05b485bc43d962b010542822e412d624c89854c2324725215b50f0d87b2c1156096b061d831243b660b6918e882a143df21e789c94c57e42da20a849894c232417661fdb061d858ec43e208cb0f658772c2d560ceb0f0d8576c15560c491c2885f2413aa0b690ada8cd44182527c99748830ea779338c91ee0823242d560c6b067585f2413aa3cc10aed8776c3d9609cb0455825ac1876091b0624876cc2b6a0b6918e882a144993) (ReplayFast.packedGroup 6 0x1e090f94822bc2bf6169d0b9d834bc2ece16cd0f76859f2568708af0ff588c4463793d43864d8b50e3d9615db0f094950e500239438b4b8265c3b2e173b055d856ec12f60cbb0ffd89e0a54870bb30b12820ec159617ea9621c300418c217a10bc24e10e2fca1de50ee785f3c14e22d650b04825224f070c01059885cc42ba21dd115724f60e139e3efd0b368a20c5002169704cb85cec1576097b067d832ec7c062a838ba487d2445070c01059885cc42f4208210fa04e20e11960bea9441c840c12d23e03188187ca455c215fb0efd82aec2e7608bb0b7d825ec2cf617491c81c300474220b309881c59c443c921039b018f80e16ba2e0384b6834ba6c0708c911fe85f2411522ae1055d85bec2e921f490678876c448420ceb0b758232c3d960beb060d8c0842f9e328112fe48ff63d560acb0575890826bfb15710fa4497f63b9e17e50fca8209263fb0b7b1a92859f27dfb1e13177ec7b6c119626fd86758908275fb0c01140085a5c132e173b055d833ec1976165d147ec5d2461fb1f4904048e3027efb0c010ba487d24101238809dbec5f943f2a337d8ed985a2c2b693d7d850483024115e257d8be78c6f42da63d110532485f618e616e9051a85d2419f616fb0b9d82aec2d2e08e7163ec5fcc17ba087c923ec79f43e9615cb04658772c3e361edb066d82d34122616830efe4cef62d1a2a4916a84f6f615721d8496dec25f418120ce50fb28208c2c6531bd8ef285b4c3b653ebd8f2887ab451621730935ec5f343d593abd957082aec2df617490f7485ba4697b0a7d05ba8e2f615ce15bb0b134c2f6144e1ebb05bd4fcf612fa1dcd159e82e0c11053b3d8f74829f2567b097d0b668270c3b993d3d851d82eca5a7b31311bc84d4f616760cbb0b9d82aec19f6176705fd87d24713a167c931ec59442e613a3d8fa48a84448c1323d8639857ec3bf6173b045d87f1c2ece17c705ba829f42f16163497eec31cc18e21f49067d85bec2e760abb0b4b8309c7eca246092eec56e451ca177894eec30842af131dd859d832ec2e760abb04bd82fec2e6209510f944cb7618e60cbb1a4482aec2e7a0bfb04cb891844eca1f28906eca6d410013f5d8400833845339375d85a2821924ebb0c011d4e87d043ce2221d0fa4833ec2e7615fb13924e576119208950525856d242bb172704538329c2e760abb0f5d85b9c2d2e08e7064b8afb258bb16f10b6a87e9248bb16ab04d58232c3d961e6b0fad8abb43cf1379d8f3e85d0c3e713b9d86b18fc42573b33110f3c4ce7612fa09bb144e856ec15461f2304f38220a533b17610ac04c676100215810f708ba763e9608cb05e549a762d5617c89d4ec2cec1976173b055d833ec17f624610fa48e27610d21f28944ec2cec197634890b9d82aec3e2e09971faa89182563b1ea906024cc7613d61feb05a287e925a3b08010bad8236c19b60acb04e58772c10361deb0ae58e8724c3b39ed04004e8762b020b4504f887e92443b24610b3e82aec2ece1f670ba385cec117608c50afd8301c45ca1f290eb8879a257db097d06ae859f414fa3f551af6c7c8c154608829cf6c7d2c534a158098f6c59e410021e7d0fec8bf043bfa3ca50ac04abb63cfa1e23173648bb67b820b5a9e76c21642b012ced85ba87f1c144e173b0f5d8db9416f617309fb6c55ac5edb20cd06244ddb63b560ce893b6c300412fa15990ecc855e246db31f10b554f5b6157a087c96b6c31cc16760cbb0b9d82aec172e099718cc4f9b6776a24609736c348c3bf9366d855d8265a4cdb16970bf94e9b62eba0d5d06a74c9b61a8a0b749136c5b2c2b013c6d8600825f42eea0af50b7a87c0c2c6e0bf70f178567c173e163f049f834fc3e7e08bf0420879043ffa1603149a8253c429a0b4b06a28b2b25d5b0c730f94857a4117a1e310bf987f743ea13cad8465824ea595b0a5d1c564d2b612f61e871c864e2b618e617e31a208bad415760cc7044b8a8b416ea095506aa8dd84166233cd1266857a414fa17670b9d8305c2d2e0c5705f185fcc17a61f8a9516c76d43faa242d13c287e4c17ba29a09216c31cc7e9a17310bd4829a4779a167d0fc98f7124f9b0af10ac04ef362f66096506524cf363ba225b50639857ec3bf61ffb0b9d822ec2b761fc7047d85b1c3b2e0b7506aa85fcc17a634cd064482ae42dc934cd8fce8bcd2499b1f290efd822ec2cf617d09066c272c19553f4d8639825ec16f6173b0f5d85a5c144e0ce705ba87f542fe60c3d052e859f2529b0ab90ac24c536131a158090a6c292c102a0d45114687ed43c9628010b4b87a5c2b2e1d970b9d822ec3d7615bb04bd85c9c2cf60947050b8211c3ff60b310b988ea34531a1f290ee8859bc108a247494c6c5f8c3f920951067c85f441572268d8ef187612751b0a23059187b342bbd228d8f3e884342cde0845123a8288c164609230b118577c3bfa1ecd0bad8229c154e0acb055d856ec15d61d7b05c38e4361662177904688ff92421b0c730bf182f54157236f50fe48255416ea1fc706138289c2c4e2eb50b9d82aec3d7615bb0bc38791c2ace15870ef382dec15ce17790abc85cc42b461f59053485e7419f20c7d0ec282e2c157936f59c7a82dd43f8e0a270b9d87aec2bf60b7b1a7ac7ca43ba20b309c7accdd43ba20b3104bd875ec2e760abb0bc38791c2b0e329099bac5f8c3e523e750afd8bcd42e76179d0f438579c42eb15a30bbc4f9d63e5215fb0efd85cec11761e87047d85b1c2af20c89049287d9248eb2bb51c3ac577c18ba37b4983ac5cc4516216ac9fdac2af418f92fb586a885ab26f6b34410b668eed6157608a695dac26747e6a08e105b08814462623be892dac791456ca0b3094dac7d841ac23be91898856025d6b1fc705138589c2e761ebb0add857ec16f60ae71ac04d2d63f921dd1059882dec6ec21ebb144a4fcd6684a166e979ac31cc2bf61ffb0b9d856ec3f8e17670ecb82dd414fa0d551c9ac5cf42fe5293586a28d8d2626b1f490ba4829c476c92e358fb18244a6c6b17e314f289f942f222b550484830243fbe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x947050b8211c3ff60a7d067c87ca42bd20b850ac285f0c3bc533db846489d6c17ba167d0bb385cec2bf6255a94edc286c3fb6337c90edc232446920c490bb485f224db716ab046587f6c3b660b53046987d4c2f9e08af055c823942dca1f450b848bcd43e51375b8b368e96a4eb708c9063985aac191617f30ecb856ec3ff6255b8f94825a42f9217b1041285fac1596161b041d8edf274b729eb0bb685cba64b708c90fb185e5418aa09130ee787b6c2bb608cb0f6585aac6ce60c3b0be485f3c3b6609690fa982f543e522f3504574966e19162e9b05ba8c66e19aa0bd51b3985f3a5d370c730fe38589c2e7615bb0b4b82b9c2fe62c9b85ee859f2693734110f94820d467c234bc984dce1ac1801209b94a8876242d563883041249c6e139e3dc1137e4ac6e6e9628eb0ade8c46c139e176d0b978e46e3ec62efd04894c46e63d60c010bb685cbc6bd6173b0afd82d1c158e16e70f948774473d60b7504138309c144e08bb055d87aec10f6158705bd8deac2c62292b19e5830843ea135eb8fe382dd473d70b9514f5c7d8c547131eb8639833543b6a0835061a82f543e5217cf0afd87fec2e7615bb05cb8765c6ae617f29475c3004635624a3055d832ec2b0e17470f6387b9c5cd608350f94857ec2e76097b059885cc42ba2098514ee87d025cd70c011bd58daac1aaa0b95151c87d8c2e5e206b0b9d825ec70d70b310b98857445849206b86398feae2d2e2fab864585fca6f57097d0fa287674115e2cb30be782ae42af2177904728e6ae10861ec304414c6ae139e0c5d06978bbf45aa136ab8600825f416ea23d90fe38309c144e173b055d87aec167615fb0b738561c16f61f29059885cc413a21f4106108208449221f790b52894ae2f0608829c95cc2442b69292b84be831cc3caa1f5919e5820d4186a0bd50f94857ec17f61ffb0b9d82aec2b761e870fa385d1c3dce1d971248823142fe608830b29822926797097d05ba88f643f8e0c270b9d82aec168e16e70ac3855e449221f79055c8220c118a32cb8bc182292459708c90fed887c4119617b1134e4e32e7e96097c9465c7f2c12d60a790f704fd2e2b0e1ee715924dd2e18ba2e0293a5c777418f93b4b860082cc44c7a15d10fa04f52e106a1dd105ba8c2f41661394b9d258344448460c4517254f92e2eaa17f29725c35146c973d830b2e8d1ca74971fc919c5855d45002169704cb85cec15760cfb065d8de2c40970c010b0882f843e81378b9da982ef4188a2b8b99298f60a67170d451ec548e2e2ada0d2e9ec5cc62c139e084506888f60a7317099714c5c9d9448c1318b9345834442cba2f0b06228cfca4d172a5306888a22a55170b3b065d85cec15761fc712308922e2cd20b749c45cb50c12d5288b8b2e8822a61170c070f344822e6816370b1785c59b441a5370b8622831cc7fe60b750fd4859a43eaa0b550fa4833ec2df6173b055d87dec2f0e1e470b4b8239c19f217f31939821f417163dbd0b444d02e3f8e0c270b9d82aec167616fb1da94ffce19aa0bd50be78d9cc77e708cb15f9c7b6c3c2533f38ba4833ec15f616fb0b9d822ec15760b47056385a5c2f2e0c2704738abcc12aa37729579c31cc3e8a37730eda859a43eaa3273043e85fcc115e158b1659833942f9d3773863982dd419aa0c3505ea85fcc2f9e0c3d1ab9cd9cc11961edb0fed8244c17661e630b498222a6ce71feb04698219274e708eb10608244a64e70c730b3487d54726a087c9a39cb74c4a6620b30ba4833ec15f616fb0b9d822ec157615fb05a382b1c162e15c706138239c3e521f45041a82dd4556608af0f9e821f417ba0af9046a4aace3fda2cb30be78322c5b792cb38b698c6f43fb608cb0ff587b5410c920b38600833c454a63d7d0f94857ec17f6173b055d833ec197638c10fa4494ce18023c3306788a94c7afa1f290afd82fec2e760abb067d832ec71021f489e19c31cc2e920cfb0b7d85cec157615fb0f0385a5c184e1f29041a82dd41aaa17f3045e8f74e3ba20be896e9c5f943bca1dcf0be782ae470820bd5144082aec17f61f8706a38309c3e520b7506048ca4417a233a49269c2aec17f538d38bf28773c12aa32629069cbd4c48462d5297a9c7f24753a3ee51da9c30042e921f491529831c43e812d5386008ab8415760cbb0b7d85d243e922a530fa0879c43b9e17e51b114a94e2c1233c29929c31cc40c61fc915c982a7477260cfb0b7d85cec1576169706138918450022b129dc9c59c43e912b9392a1831cc7fc61dcf0bf28aa4c7f86165d0ba4833ec2df6173b055d85a5c184e2b1312304aa4e46263a130b2e8300418e63a9d0ba487d0419f616fb063885cec15763a3d0b4b8309c56271669061e8bd8246270c0106398217465ba1f41063887d24747a0cfb18e0830f42e76173d13364e84e1802165d1d4e87d0418e21f491d1e833ec2cd2173b17ee87dec2d113fe385388255464c63b631771833c44bc60b75061382aec2df634a292f1c335417aa17cf13ae87e9410ba2b429771c31cc61460949055d833ec15f60a0706138265c2e7608bb05ba82d1c186a0bd50bf982314187a22e50f344ed8e18e63fc304a4833ec2df6173b055d8559c2d2e0c27047382dd4186a17f3061e831f42cfa085d055e4c98e3bca17cf05ea82dd4184e0abb0b7d8ca0416ba38429031c908c63862923125182aec197616fb11518bf0c2ba2085d0598822bc12f627230b9d877942bf61e070b4b85f3c3e520bd50b048ca5245470c010fa0879c46947165d0fa44928e3af60bfb1a7a4a28e3ba21f289851c3004197616fb0fa0879c4129127239ae1857441662097b0b9d857ec3c0e16970f94820d4652929238ee785f942cba36229f11c7f1c12d23ae09b11c300455c20abb065d85bec2e921f4904b88ff0c3e81242394008765c2b761ffb1d7e87ca27f871e0916e14bf0e55c20abb0b7d8ca042e9233c38be7878243bca2dc384578d70e19e2160912be4e70e16ea0d550bf94c70e18020a9d157082aec197616fb045385d243e9238c106008202414c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ecb0fa5825ac535f15810fb08da02435f332f13fb8fa3c441e32af14a88a59c2d5532af8469876cc3fb60c3b046587b2c2d5609eb0ff58786c168a1ed50464856d418ca16f11ed84ccbe3cfa1593132789c3c499e282f1d178230c3b660c3b164787b2c3c36262f8aea8815a745f08010f3e877f42eb60acb053585ce4117208a118dc4a0be10021e7d059a822d4599e3ecf046587f6c3b6608c30efe85d6c3eb60acb0f65829ac135608b906808a5427d9f0801046485aac18d62951054885a441a0229f1059c4b33e1002394f04644933e100208c90f6a8234c3b661fdb041d830ec11960acb0f6585aac11d61e1b0bca856d4629e394f845882ac41049314f8400823247c9f2951064885a442ff1264f8adb8223c754a0a150f6d8576c3bb60a9f046587b2c139616ab0455830ec123629510ed982e942f4a15b50be287e227b1f08010fed858ec11961dcb063582aac5e1e1f389f47c28543c2a0cee9b47c2004119215810f7082a443d22096d0fd64b23e10021fdb0b1d8232c3b960c6b055582ce45e1f08a10f50831224e1f0beb0bf58232c15960b5b041d8a55a5a1f080104648f03c15620a151fcb833da421f1e6b0ab58232c13960b5b051d8a55a541f2a4311074c83e2b262a429107c78543eed3c0f840082324656e0a81054887a442b6e0a0106808e6dc77ee27f78f0a8275a77ef21b718db879f411a63f970f6a876cc3fb6083b061d828ec2c7608cb056587b2c13961dcb0ff585c6c17360b5b049d85fac16361e1b0aed820ac15360aab0b32877c452ee08b50f5a826243c4a15930efe89dc4131609ad0f094a5de3cfa2bb7103b855f440ae1f350f128562468ee08131204825b43cda1ff49a3bc79f43fc616830fd682334171920778f3e877f44ee2098b04d6831143c252bb78f3e8564c3b8a1dfd052489dc43d1a1ee09cdbc28543bad29b79910857ea636f0a45053c486de2ad609cb051d8869a6d6f3ad7040049ade2ea625909d5bc347c182a1eee995bc28543c2a26d70f398c2dc19de0b4514b3827aa616f08c917eb8a544426e1ec50b6287e54176617c90fed858ec11961dcb04f582aac2e8a16f10fc4484de4c6e08d30f6a8b75c3b652637868f85d14546f09eb0ef58232c13961fdb046d8a55a486f1f2b0fed82ecc3b661dc50ad287e225faf16ab04d58232c3d961fdb0af5876cc11a6174496ebc30ec3d961e1b0622856d253af32dd0f9e8d22243af0b7b1bb087aec17ba3e10936bc311445ad3ad785d882ea419820a48916bc23244f2e3f97068f833bc6cae08cb0b5582d6c52a22957041d830ec15961ecb0bf58786c2f2a08250ada85ec43baa17c894abc79f417661db30ac985d4c3bf936578f3e8286c3fb60bb30ed98564c2d1617530efe87d6c3d9609ab14a88815e2f2a15b49fcbc7b5411a63d411b3949e5e754a0a9f040f87b6c13b608cb05658a91c2fd61f950bd882092632f1e7d049782f3c3f9e15930569877f2752f08010f3e832642d321e9904cc87d5c12ee1e2f0f0085c04488e08a91d8b82854482d2717861e8222a762f25670ee785f74188a27e71ad38af9c3eaa0b5506398322c2fe61e9704cb8565c11760abb0f5d8251c142e0847067c8a05c482f17cf14b38a91a502f097d0bf182ae45f0e1d850ee18778a4fcf09cf0bca8fa9a57cf097d06398d69c16ea1fc704138309c2e7608bb055d82d1c158e16e70b4b85e5c2b0e1f45064585fcc428e08cb0b558a91c52a217cf055c8be1c3eca0b530678876cc2c761dcb05558312412c215791cd585de24acf095506228c59a52cf08cb18d34c59e6d4e3ea704e78232418e60c8b1ad382dd43f8e08270b9d822ec16760ac70b4b85e5c2fe60c3d10a38232c2d562a4714a885f242f9e1dd5055c8e4ac418d35a79a9382f54119617cf18d3c7f6c434f08d30ed94fa9e47fa295110cc4da9e116a1e3506458e49c6a4e08cb0f6d8304c3c261f630b3685cbc107a0c7319938851c2fe616970b9d85d9c5a4d33278bcb822ec3ece2d279ba5859f26a4f319b137e8273a724f08c904be831cc16ea1fc704138589c2e7608bb0add82cec2f0e1e47056385b9c2d2e1797057385fcc187a2147046585aac3b563673137e85f242f9e09cf055c8831c18761ecb0aed82be419f215850ec28234418261e130f31859b411160c7d0b29878f411060ce90ee1833c42dc920c7860082ecc3b66169305a987d4c111616e504578798c19e21f0915e887d0412c20ad919e54851e3db61fdb05d985a4c11161e6306094a91e119216ab0ff58b1742f912c478fe38fa04708d244786228ae1a708f312106004a11e18e60c2704cb8f92c16e92f878ba387b1c3e8a08e49dc3c7f1c16e92b8797438961c119635870f6a8c61a6b0f367318c34961e3fb61db304698c61e142a17ce90c3c20942f6217c89743ce01c139e342504b08ac6c790d32878bf9828d416e93c8791fe89bf452a208cb0f6d87f6c17661db30b4989c6c2cda219905ca8322c484208d30fa985bac182617cf045787b2c3cc6320705ba85f543e523eb10b97855b4519532078fe38589c2e7615bb0afd82b9c7c8938079d3d8ac6c12c225fb05ca8b5ec11921fdb10f88232c135216ab18cd85f247c460b7492fdce5ec69f608cb061587dac14361fdb0ed985a2c2e2215b50697820642ada0c510bfc4d3ee119216ab14a88b5ec10760c3b10f882b2c3d9608eb0f0d856d43baa17c90f5485fe25af71db30fa987674115d397b933d8a5446976217b8ada8f9ee123609cb0eed8784a4cf73bf30b554e9ee119223bb05ca878d47776166d15f98232c2d56319b05ba87f1c2e7615fb0f94825a47b613bbb9a4d85cbc3cda325a91ddc82ec597629510b558232c3db61fdb0ed98234c2f9e1e1305ea859b416ea349b175a85cbc2e22238a965dcdd6c517534bb8b45892ee3b6638bb95888784a5177259b04658a76a4177097d063985f8c3b6a375b157082aec2e8e1ec7136d8a54453b608cb06458cf6c3b9e1e5506aa85fcc2d2e1e970acb8765c2e7608bb0f5d856ec2ece) (ReplayFast.packedGroup 6 0x96f28f0c28343bba0aaca0f0ddd84c6c216930ac99338411961edb0f09825b43cda1e6f04b783174141a1ddd1a208d5c46f6a0abb0fc68e42299c31e7d063982d6c3bfa383106458784c2fe6096d0f3685a5c3cde096f0b9d831743bba4f618bb3859f2eec35c610bb387d9c2e7608bb0b538769c2f2e17cd22b098d8617661fdb061d8232c3d9616ab0f0d8a544eb422056a2b0c79f42b260bdd3d30877f416b61f5b046587b2c14361fdb04d5876cc52a2168b10a382e542b697a619c18890c43c261e6304b6879b43cde096f050682ab2b8c31e7d34308564c17ba167d062e914843cdd78618f6d8e0c44e216861846482ecc3fb60c3b046587b2c2d56093b0f0d8576c52a275a10f09856d412da1e6d0fca879bc12de17c90fee82cf42cfa098b0bce87d4c2add75a18464878d43daa1dd53fe05e68618e60c3d0f858f52c3e5171a18faa89c5aa343094f0bc787e3caa420d4f33508232cf8826f41225059a863db61fdb0f0982ecc2d260c5d0f368d104169e0abb0eee828346ae21fa70533827b4ec4237b4a250c79f412fa0c7305ad877f41686383112188322c3c261e630f3682d3cda420abb065d87b9c6136088304bd855ec2c1a173b045d85a9c2d2e1da714d85b4863af624a33a90c35442e6155218f3e9c4848a433d51046582d6c3bfa383116a85c4862b26512185d99848671a20c3aa090cfd742cb21e78af10c7c1446a25620a710c29642b0176218fc682bb2ac430c0104be831e4c4420af50b7a858dc17ee247504a758886100208c93be0822041522169105008340416ae34251c989608611965240b410c264c17660c3b0f658576c2ec60c12bfe0c5d142f9217b1051253f0619b20882bbe0ca8dc4e1e654129e08b544fe824ec10f6d8232cf88153c184be95d042f1e0d4f3fa093b04f88208cb0f6d831743c2634410f3682aec169e08a70f738e32c141a2b3d04418210c3b994ec18464879f43fb60c3b046587b2c2d560ceb05ad824ec3c3615db0efe8784c182615d50ba98262c2b5a0b3d0bca8a7c42d0a17c90ada87be43c720ca912005030611a6098abfa0c564c17666f41861d87b2c2bb629d0aba0d0d043b667c4104658286c2f2a15d50ba9856d461a22950a1a0c7f6c187608cb0f6585aac3c362951131759506100208c90f3e82ac42c020b010b3b8e6e4437e08b511b79710413065241046582d6cf8821dfd051d8e0c413962d51041587b82a4830bcb0f6d8b5443dc17c4185ad8a55ab88308010464822c415620a24aa20c2dec1661644184348c7f42e6178418400879f4153216990f4c826643eae097715c55fe0618021f790bbc830847a01778184be85f8c110615a30b7385cec2bcd6b818bf2876ca970308c9064a85b2413920c191cae5f60611920a950ba25b606129e0d111e365d60619da0a1caac0c79f43ea60a8b0f079540491020bd92280830043cfa097d063585c6c3d360b9b05ad822e43bfa0ae1064182e34101e1d9d0fb68d10453ae0abb0bdd8229c3dce08830bc68f4943e821f090f3082344654a0c6ca440c79f4ea0208cb067582d6c2d0a1dfd05418fb443d0636f904ed8576c15961ecb05158766c1ab60c9b1465831442bba096d05a682eb47c817501bc80879f2aa031e7d248091406119679018f6d82f6c4f720c12a480c79f416d60b5b047c877f415062bd8af00c79f43e5608ab05558232c3d961dcb05ad8576c2c7626b70ed95c8063cfa2d0f1e7f828dc3bee0cfd17ff822d43d6a29510b55826ac11961ecb0fed857ac3b6608d31d5b85d14413635c497ffceffc142a0d1e93ffc339c14f93bff957f831e473fd33ff984d855ec722208bb041e83544611539ff8f0a87bbc45fe0ad50469876cc18761ecb0f0d8815a55ff0845052288bfe7b1e21a69e7fc79f474be0bb30fed820ec18760a3b0b1d8232c15961ecb04e58772c3e96162b0b55831ac13d60b9b05ad824ec2b5608eb0bf58356c15b61e1b0aed820ac1556307f0adb8223c11fa3aa514a882114148a3d8e983fc92fc4d7e21bf0ba28eefc736e33be9ddfc2114148a2c8e99dfc2004637e3e8f16478a90c3f6237f9045085602637f2a1f198f486fe100208c90458832c43f1126bf845a8f2fc599e0cf7060a87dda797f174514a883094603d24bf8400823243cfa3e5f1f6f830e419861e39069c898fc467e08b51f2748cfe100208c9171f856047fbe0ac10fc487694427f16f11ed8856d25c7f27f71b1fc7b5440ad263f840087ad43e6a383f050089fdc184a09a51b4783122707f08010ac08ff7c14e63bde9fefc232443e20c4905d8882c277bf0801046482b043f1216f10be487b446d6e09dd0f368204c185a1fac9f6fc79f43bfa32df0422829143d6a3d8e996fc200418f22d5f14a88f63c2c723be9056a8dfe43d8215b505608760c3f1215f90bd28e744798215ad04c54b57e100208c9054885a441a0239d10f9c4857e1ac608049f2fc2004119208b105588a83a74bf0801046483114435e3a9f0458832c41562088f1acf87ddc182a0cf711cf87e24166a296719cf4ae7e3cda0a0e99cfc7fac7c41239f85558772c2c7621a69acfc9c3c104a08b50fc487cac155608cb0ee582d6c2c7629569d4fc20045ade249f1d528eebc2bb608a11f924927e10023fef180f8a87c663e295104d5891743d9608a10fb0889b2663f0801128f822843d423f6d0f3c4947e423e08cb0f35883746d01211f840087d2c18d61581065c87d8459092a1f8400879f411863131051c876cc2b020a3b0fb08ae72603f1dd7060a8275a7fdf08010464879f42b26210f13878da0411421f61151b85d1446de38ef04618330c62621db30ac087f6c18760a910f488232c3d960b9b0f0d8815c3d160a6c9c77c200411921e7d0efe85d6c19b60acb0ee5829ac2b962689065c48dbe116a1d8904124b5be10720c391dd7820041192246f064885a44434e1e7d0fed820ec11960acb05ad823ac3bfa0a830402491be100208d30ed987f6c147608cb04e587d2c2ad629ae9dd7c20042b6e3aa50f6d8576c1196)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcb061d9c7243b660a8b04365272690121e7cb8e4c20543fca16e0b0e4d9124127e0a4b2f64d2b243d1a224919e08784c3e9a1edb046582e6c2db64508a564c79f4b4926b49123e88144de9209130f6d8576c11961ecb05ad8326c3bfa0b4d3204877d43bca17e505ef82c7c13de176d36c05bd2644921e133f4482d343db6082d046587a6c17996b498400879f41a9a098d19e08784c2b021edb04ed83304158216c1046582b2c2d560b5b049d856ac3b360d5b056d877f41ac61d83320487ccc3d260ab5049a85cd4ade2098aad24c20043cfa224919e08784c119a1f4d0f6d826341196158105ad85fd43bf964498400879f4d5121da305d185e8c3f461daf0bff8284c14961edb04ed8576c11960acb0f6587d2c11d61d9b064d9b624119a1f4d04c6856043b821fc104025b626100220513f448333c1a9a0ca10b2e85604b4120cc10bb6858b418fd6189866085b0410097e89840082d343d825f70a744c79f444921e130fa68276c2bb61f433e845aa26ca127b093944c20043cfa0a4b04898ec9457e21edb04ed8576c11960acb0f6587d2c16b608eb061d902243bfa60898bfa8c532811308010f3e856343e8615810ed9877043f82173505025ec26c6124b08ad84c79f42d063248a584c79f41ac622ed0efe58c2644921e8d0fa65f42615961ecb0bed830ec2d666b81257859426c3e26408a284c20043d1a0b4d0f60856042e4208a1063682a2c15857e099df99e822bc13173104bd855ec2e7608bb0b538769c4d797a099dce879f2b413238110f282aec2ce20cbb0b7d8875c83617c09846485b5415aa17c9047c9502610a20c04b204c292cb01278099c188784ab0131e7d2804920263bfa3bf305ad5402651e20d630400879f4122627d10f6d8276c2bb63f5d046582b2c3d960c6b05b5833ac11d60c9b061d82d343b660bb306508260c2b020cc11b7c927c440120c5513f8527c611f2215eb8f8c23243b5215dcb0f8c5ad4126a1735397857bc6198216c1050253bc647022a110ba455bc611920b3d0be482ea413ba1dad0b1652bc610161d92b978c20043cfa60f1066087b042d821e130f6d8576c11961ecb05ad8326c169a1e8d0efe9c3c61ac636f8a878c23ac140960f19ea196dc281e320513fb8cefcc3e955f7184008784c3db608cb0fa582e6c2b0217210fd656dc6100217e50ff28afcc11961f4b05b5833ac2b020ca10b9082284169a1e130b428276c11f20acb043582c6cc2e15171867485f22c2e35e71060685d6453d55e718f3e85a0c2b062a38bb38c300412fa1f49067d82bec2df6173b045d82aec167616e70edd8571c184e1f41044182dd459220d20b238c20543bca0c4ebc38c77943b65587184be831cc3e260c930ef6541c612fa607184418776449217fb18600825f43bda15ed0f2196ec43cd20a21059683232b7630c730b85825541aa573b1861c877f2a763085b052d9d6028763246105ee85fcabb6315b904415b6c618020cbb0b7d8a3f2ab632ac10fbc596c65c821f48a2d8c5ea414d21f490b3e8b1842df571b18639875cc187a3fb4a0d8c8a0c2e917eb1857487ca2bd6317a932205bac62e76097b11415dac643ca17490fd488a0cf5630c7305bd8dd843d761f0b1f0854ac6167615fb1e0050ac611061db90fa0572c63ef228710b98532c6133a169d0ba7552c62ae231e4b258c7dd411ea0b4cbc58c79f43ec62a3904898260c4e221edab058c79f4162617130ad98292c5ee14f318400879f415321e990b97825b414960b2314f552cc6100208c9050287fe4192208f8be98cf52c16ea2ced0513857443d765440b298c5d9c7d026a10bc98ca5443f1159318efd89e0ad2633441175a9554415760cbb0ac387e9c14ce1ee7063996344a7a217f3061a82dd488624c310fb38339c11761ebb0ae382dec11aa0c690b98530c62cfa0a7d0b34822f4f1a144319a5a825543e5237610afd8bcd42e62173b057687eec2ece167d0600825f43bba1f510fc08208414420c2105f68254c6e4953d18600831cc83a2276d3508859f43e1679a1061e82dd42bf6173b0fdd825ec1662173104c28a7743ea141d18fee859f42ece0ce70b9d87aec2bf60b7b059885cc43ba234d0b568c300412fa17e30fda8792c50021e971ca1822ec3b320b990f018251c142e268cbc68d85443e5158d1bfa889db4d4223b4b0b3e825ec4e8279a0bfa8c31cc2fe60c3505ba82d546ec2276d1da551d461576158713b656d4618e617f3061a85cf416ea0a7d05aa85d9c6ec2173b0598857ec514555518b4b8765c2e7615bb04bd85d9c3ff63580b8a8c31743b7d5151862e8353ac2a315fb046a85cec138d5e51862e8277adca34a510f3e5394618ba0abebb28c234c2de209b30fc48771418c95a518f3e8a55c94a309230b11877f2a4a321bf0b3b58946119215b50f6a877542e8a2186a628c7a1c4ed97451af109a08490a164518f7187ab288a30c0104be82bd42dea3874a428c31cc546e270f3bf09f04450022fab3ff0879b412da4091046585aacf882083b061d828ec2c760acb0f658272c3b9615ab06ad8786c2bb6082b05558304ce9224691046b858dc1a6e1737369087f7415760cbb184d82dec3d760ce7062e859f28d2351a114a896a46119217950ada87b543baa17450be4827742f620ba905fc82092e92308010464822c419620ab10b0082c042cee21bf04249744446dd409184008232417961f2b0fb58286c3fb61db30bca9b444c22208b106588580416021677166782124ba231f990f705b446100208c9064885a4411ae1637069b85cdc2ff26d210bcc82aec71956111a8d09044652ae168b0fad856d49c231ecb04d58a542ac23080110f88312445961fb113e65a8462ece0ce70b9d87aec2bf60b7b13c15f0462d2e09970ecb85cec157615bb04bd832ec3ff60b310b98877443e520d5137f0879b4ffc33bf31c5d9f102dfc31f2f05ef89e0aefc31e7d0fc785b5c2eee166f0ae790784500263610b4b8565c2b26173b0f5d8569c134e17cd3c308304c3c261e6304b6879b43cde) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fb0fa085d243c121609049953be613f664f90add82a5acdf31f49237cc33ec3df609fb0b9d87aec2b7616e70ec382a5cf9f3097d15609d9a43f66177904118220ac9f30c730ec59a462f1f308010600879f412fa0c730b3887d2419f60afb0b7d87bec2e7608bb055d87aec16760b470b7385a5c180e08c7063385e5c3af60c270ec38329c16ea6939065a85cd43bca17e533dc827fc3bfe1eb70b8787abc147e0c9f0ff787f542fe6707911769a1e42f3216d9056c8220c3e820b430adc82c843bfa17791b248358c194609130f5f8276ce5120acb0660943c2d0f315790f3287c92e0f3097d0b36999643cda1ebf043f828f43cd230e516e29fe02cf7340590b36879f43fca1de50bf285f743cd2179128dc966e4162617130b59830ec2eda1ecb0b3f8576c5c6959b98f3e9f4e4ed7216fd3f6c546e6119216950bb68217c3ec609131d7c83012ed7308010f3e9cae43eea08f5067a90364957348d90eef5cae618021e690bc885db4ee724319245c87d043eda6b19065f87d8c137215790bcc8dbe291730c0104be8760418425f391592857babe7322e50462879942af177398400825f42c020b013cf487ddc19ee0c833fc08220c1946486904075f4e610021e7d054c85a643d3209990fab825dc105e38d31ec15a4e610021e7d2b1c82a642d321e9904cc87d5c12ee082f1ca587abaac73443904ff877fc147e0c453cac9c8e294730d510f345c8e618e60c8b0bf987fccd0d228f10b1e879a42f2274d906a8821fa887340590b368311410021e7d3fec87dd411ea0cf5326c5ff66efb260b10fb185db42cfd77d9a0ec82324112a169505af9d764da3253d90bb68217aa7b338bb05d985a4cdeb20aef0b5285e6453d575d98639830f4107a17f3042f87f5471761e1f05d9876cc15a678b0a0ecd3b64fdb3088f218c92864137d4ed9863999b64187a2faab36cc79a4da3217910ff99a1a451e274d92e6c85cb411161693221457366141e4319250c832fae9b3096312528244ac9b340d90eef85f743cd21791246cc7d8ce1b309130b168f7c413b540d98eb69fd6613be5f59912482d32deb31e7d04be85a4c2b26088b0f3185fb4122626910f6d8220c11960b431f8850d663cfa0b5b049d8f0c43bf94d5986229ff82eab3159334345556617661db30ac99ec62f2b3097d0b3690164ccb21ebf0f36821fc141a2b3d0ee6894acecb14e59842295962ecb30a3d0bf6559664f060b6eb32cc55b4ea42087ebd2cc5e642af15a598ebd8591c184e1631048287a1416e9425984648784c3db608cb0b55824ecc33217c8b22cc7a8c5b8944598ef285f94d63232810af75216618e608e704cb8d18410f940598639833ec2df631c10b9d82aec2f16169714c551e66184e1627055d856ec2df60ae732d854e66ab320abb0b7d85d242dd21ee905ba8e2f410f9559986138239c16ea1de9043e5666693320abb36d85266618e60c2704cb8ca1ac3331dd520ccc2cf413157e998f098262c795a1edaa74cc5db42cf97699860087f1c184e173b055d82cec2bf616fb394cc7d242e9209710fa082024b93316710f945b2662e920cfb0b9d82d1c158e3288a24cc7d24a1321748ac4cc5d24dcd21f1ca44ccfdf414e21f28a84cd98646f0160998fac8795411497f198be485b5475016f198bf985a5c2e764c50ab8cc5d24774a0ae4a38cc35545f557b198f3e85d4c90116b19aa5485c7a96331e550fac87c92a6331ed90fa058c662cc20a4ca18cc7934a9517d19855d832ec45056d1986398309c11ce099705ba8b98410f979198fa4918642e916919956087eca923317a1040487ca42f521630a08cc25f419f609fb0b9d856ec2dce0a9739b45986618125018a30cc30043c124818ad0cc5e2c15796a1984b887d2294331f6d1a205c866112e5b690f9187eca84330c010b4b8265c3b2e173b055d856ec19f60cbb0ffd87d242e9248198fa082824a0330c710f945806618021f17064b82a5c2e761ebb0add82cec2dce1d8704fd87d04ab6216210fa45cfa617e216d5198e58fa616760cbb0b9d82aec19f60bfb3af4c7d242e921671050487ca2f3d308010abb8343c2e1e0c8f04c78580416026269040783174b0d268e9140085a5c132e173b055d833ecf1d217493e7492724e9d224babe74c77942fca0cf7194087ddae9d30ad30669833dc12121e0ebc74c59dc102a6868b474c79f43c261edb0aed8232c3d960b5b061d877f42ea647690b3b820543b6547698fb696822f6d332730f9456da612fa1ee7044b9cda611061fb30bc185eca86d3173b0b735f5a63bba0a0d0b3e85d9c3ece173b045d85a9c3b4e21b0acb4c29843e81696984be8561c3dce08973b348ab04110617d30fd95b9a62cce4e698b9d833eaecd3097d2ad88ab0412860872bd34c5a8c2db21ebb3934529a62bca1fa4b934c761c3ef152699630821f2c4d349c93c04820543fca22490f098576c3d961fcb0f4685b843e9958698f729a1a6f01249c8a434dbea41ac6091315f88576c2dc21ecb0fe55bea63bea0a0f0bb6952c2af531e7d3c048322c14e634bb24e48320c51e238bb0ed982ecc3ea608d30b49978041506159304c18784c3c1e0cf715f887ddc3bb61d9d04e585eac123676a910df822d4ab0176a9863985f8c2cee0c191940952c42b6a0abb0bb682e54102e09970fcb82be42fe609e305ee8222aa9530c732b1487a54132a15950feb858bc173e1f5f046f87b7c16ea0a4b0fe38309c2e760abb056385b9c2b0e63293494927241ac66409394458ca612fa08150ef285f94c252164f048f85bbc11062d650adc858243ec9692984be82d0c110678093094c20543bca17e50b278247c2dde212516b2558a6100208c90f3e9872419220a910b4887a442b6e1db7043b828041a020a4b2fe4855f4c61278293c04510a671760bb2bc14c5cd4102a1fe50bf285b842f960acb0435823acef915fc98f3e90f24af924808bbe4c5d642ff157c9ad848afc451e21df5040a85f942e6e176d05ab952c413ad43c9bf048244c3db615db046587b2c1736) (ReplayFast.packedGroup 6 0x1dbf0b4e85dfad3ab09bf0b4e875fae3ab0c73238c82fbac3ab2cc1060050756f12a69552b6a57b5610021e7d0fba823d4feb156d58400879f496aa52d50fba823d4169a72d5862288922a5ab44d5062295c5410be1f6304898776c139654d58bd58246c970144d586399dd542ae21f49067d85bec2e760abb0afd85a5c3e52655505ee8beaaeeab0c45040082324863215c90b0082b24c5c94b5584df8277c86aa4d590af750d562ae21f49067d85cec2bf616973caa87ca2caab485906aa94e62f2ab0c73238c9df92d2ab0c73065a824d42fca1fe50ef29f654bf2a09df0407911642bde171f055d82fec1a0e0c2704cb87ca4181217d505ba835542fe64859045e8777417d20cbf046887d8c12261edb15b28274411961e6f19d2833ac68295f958400879f4cf2a1f75047a97d62cf2b0801046490c642b92088f0b0082c04159262e524349e7a2fb2b0c0104be831cc15de1e1f0ab88a20465021f49055d833ec15f60bfb06838309c132e2ae10b9d822ec3e520b3b0b73876ec181217d505ba835542fe64859045e8777417d24b250fe8827442f321f410fbc892444a4a2370bc4ac79f4162617130b59830ec3d9615db2b8a859fc188a2e34b78ac328415821580bb8ac7d4c497557158bb68ab849de221e51c889f462d62b0c83044152c5617d2382127f254c563eda4a19218ac87949de20abb065d85bec450676b104bd8eaf475c179158fa9876cab22b1f6d157082aec197616fb045387d24ac2a1748af0ac784c63e24358a70ac2b4c1a720ac2ab0ac300412e26db10fa087ca414c215fb0b6685cec3dda4f60a10ac234c3d657c158639830d4dfca2c7ca60ac7ca42bf61dfb0b9d822ec138e17670eb394052902b1ee929349b6c2a02b0c730ab8823543ae60bdd1eb65bf96b4320c72a7f2c5f543c6577e5accc82f74a73167e59df982e6a8fcb0c730b8587c2c3bd96be5a1028220a97cb1fc904548292cedc963e58fd4859a418d275e4aef2c25f4170616430fbc5d7963e920afb0b7d822ec15760c0704738c9cc3cd171e58400879f482423f5d0efe859e43cf20a3927105db9618e664e50fd487d543e920cfb0b9d8feaa95cb0b6d0b985cb965a86095aa972c2f3410d962e584478200411920b010f648203c3eee17e52bd459396ba0a7a852b5294d94b6ca16710bee87d24747a0cfb057d85cec117617a706038789c18ce091705769fec2b6cb1f6d23cc82dd4e58a3b92a9b2c30041192097d0639877fc3d6e170f0f578257c147e157f0b4e87afc2ce21f49067d82bec2df6173b045d82aec16760b470bd385b9c2d2e1dbb06338245c2f2e0c27057682dd419aa4ea5043f879b4a74a1f41046083434188a15ed05f6829a42c7a1693069085fcc12860c350fea8354c16de0c9f066288f046c921de50b6985f242c7273e9118887acaa74b0c450464825f418e65ea50fea858242fe6163d3ea288f043bda08830be48794c3f721f452b8c82d4c1a7a7e98af52c327c2da64258a752c2834147a15ecab52c30043fda6a8523e29a4943c12572505ba83354848a0c710fa4833ec15f616fb0f7d85cec11760abb0f5d829ec162e0c070ebd8761cf04a0c73061a85fcc864a6fc50b1e879a2ae4b0c27382282aec18e25b258b7d87d22d64b17510f3452c96119208950b4a8a7ac10bd4325bee2831c43e920afb0f7d822ec3d760c07063385e5c3b0e5824b492c5d2419f60afb0b7d87bec2e7608bb055d87aec14f60c07063385e5c3af60c270ec382dd419aa097d0639859c4984a1d8b0bf9858f4e7894c25860096094186a68450ec09e09614a24104ac12c300412fa0c730bf99f7142c7a1e693ea2830846e496fc58600830844922157905b2878ca8f8b1697210c85cec3c124bc5867d85d22e78b7d45044187b0c10461778bee2c300418e652450ba4833ec15f61efb0b9d822ec3d760b3b05e38599c2ace1697060387c1c3c4e0c670bcb8761c194e1f410bf994b14d18a1dff051f9e312e58b1f6d202c54b163cfa0ba304ff90164ae8a166d0f268204c2bb61ecb04ad85672f18b70c50f579a31680b21f6d2ba25c31612fa4d452ba2859c42c7a7d45044183134197a0c9caba2c30f4f68a47458b38879a2f68b17a904a89f514a0e21e530bf68222c195a0c8cbea2c9a4414a617ecb6a2c7a342f594d458f2687e34193a16710b1e878f42b3a1e690f2d8256c11961ecb0aed9e91417aa564505b782114cc8956458fb6916c2cc8b0c1306b190d62f48b163504be832f4a88a7c4504415491618021e092122d8fa43e817c458f5c8d902b88b178d04415b1163cfa0b130b8987acaa88b097d1348827342f060b8338d05a11618e61d8b20225c11618021fc71d208309a808b0c010639966142e920cfb0b7d85cec15760b3b0b33875ec184e0ba7047387d0416ea178b064e821843f1a55850bee821f2ab0b17e30b1882cc41aa208ecacc2c30043c121f41059d87cec2e7608bb04bd833ec3f8e167b0fa482dd42f520c3520825ea16da0a730526425aa162dce1ee704f385cec157615bb067d82fec13767918a642d9c14d40a788527829f814dc09788584be97c14810a08830b7385cec19f63b92a042c2e4ce80a17b2af82d17e482323b92a782c2a5c2b7609fb1dc959c16ed320b750b3887d2419f64369277c5cc1610d266f8a982c24ec13156305860087d04c03273f8ae82db7e4f1f16d05863887d2413f615bb054b831c43e920cfb0f7d85cec3d7616e70ec39f3e2820b17d10b185f8162f266a04af02c24f4fd316e059830825f29c0b3221059d5d816167609bb0b9d856ec3d0e1f172efc5a81618e617f30b3885a5c9cd21f48a102c30042d761d870fa0876e42ef17405a2fc8f08411162d6d05cb85e5c3f2e173b045d82aec2bf60b17057d91264abf21f48a7fcc2aeceff315870f739d7e2cff30b750fe38309c2e760abb0b73937e2e7f30b3b04dd85cec2b761e872efcc279cf9f16df98b3899be29bf315873afcc225cf9f155f98ba491864126545f9860087c5c152e173b0add82cec162e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e130f6d8232c2d560b9b05ad824ec11921e7d27f685754803a1dfd340e85f2411520d452f7656076e41a1748b40ec79f4167a41990b6887d0c18d9401d8400879f42d321e99137e53fb687da09cf0f2292f94bdd947ed8400879f411ea0cf50bef824f43c2663ed946085eb287db267b26f687754167a5e14a6f6c23242f9208a90f3e920243c261edb0465858ac173616db3b76855bc3c8a5eedb87a91be4999a1748bb76c7b4c127a08010ec69c3b2f5db08010f3e85d3c171e0b570f27824f481da1e130f6d8232c2c560b9b05ad85b6c12761dfd0f6987634c33270ed8561831b42d421ed0a076c575493921ed33f4c5bdb63fda536ca7b6c31cc3c0e09070b9d822ec3f8e17670f4b82dd47ec2087ca9b6d91b4bada486d0f9e978b2badb08c90f3e82e3c16ae1e4f39728e2ec67821e130f6d8276c2bb61ddb046582b2c3d9609cb0b55831ac17360b5b0b6d824ec2fb6096b048d877f4706217530f59986642f920ca904d4856d42baa1e8b2c96591b6e15a486d05c78793c975a6868a436c31cc121247c51cd285d242fe60cfb0b7d85cec15761e0706138239c8b9a73cd2556821f2975b1e7d063982e3c16ae1e4f39728e2ec3c261edb04ed8232c159616ab04f582d6c2db6093b0bf585f6cfb021dfd315682aec1a0e0c2704738265c8b9a73cd053e821f42fe64aad8bea87c2c18620b74b156c23242b0e175330cc87acc2f920d450ace87a3415861d9305ec87e54f4b20824b856c79f43c7a1f3d2f1682e3c16ae1e4f39728e2ec67821e130f6d8276c2bb608cb056587b2c18d60b9b05ad85b6c2fb6096b0efe8e0c42ea65e150f5985754b25b08010ec985674e3ca1e8d325a82b0c2d420b38af16c25f418e60909354291f142e9217f3067d82bec2df6173b045d82aec2bf60ac704638789c18ce1797047387ca464e64be50bda8784cdf9a15db0f65830ecbf9a16e52ee6976c2bf9b0b530ed95bf3612fa1e130aed87b2c12b66bcd05199773411056bcdb64c97734a39973cd9c9291732a79b1ed5063258f3615760cbb10255f73617aa1f64aee6c2f7410fa1f3d0f94859c4c7ca7d44a2e6c31cc17f608e704cb87ca44eca087ca8e6c30042ae24c0d05ee8794c2b3a17ed044585a943c9a0921069683232b59b1e7d046987b5418ca1feb046587b6c3fb60913054187aca999b0c0917089a5a2a99b0d6304ac85e54547178cd862290332b19b0c6b0ff587ce43f4970cd8f3e9433617660a830409503363cfa097d3c26859dc1896444d0fda855d4500279e90b4b87a5c132e15970abe8320c102a173b045d82aec3d7628f105398d2ec3d0e09470f738211c11060c7904be892442f32320f0fbb87d64b1ea0cf90b618328c2b860d630ec28203c12262bf1120485ddc3db65e011a588232ca4a20c6b045a822e49101444da7c69be32f09b7f8d04258a004132e47c5055d8783cf9d27714bfc6d3e3414966f8d86a29e7a29f1b0c83063c99434d91a0a4b3ec697234b11a08150bf2859dc3eee0d4524345f63612c21e130aed87b2c11560c9b3686859dc3e22204b040782cec197608cd0fa685cec157615f50efa833ec10ce176705fd8283c3bba087d0b468783c3e7a1f290b38857b4123a0b48ae46c7db4101d6c8db586930341576708d04078292cd11a588d86a295ea2d11b7ce9040a859dae11b0c0104be832ec2b0e08a70f738220c567a0ca30ae68213418461f41049082de2d61b096121868812c19760abb260650c362cee6d0d2e86c312cea196d0d8bc482ad41091750d96a1822aaaa1b08152e06594362cda690d0b88825b4101d690d84b68203c1802097d330682aec197608a70f738220c1946620d159e598361a8a4a18a306df7d418e57a0d86a292f94ae296a0d8f94820243e81720d855d830246c21620d868685734f81b084d0fa05703651e25b0915f85303618e60bfb04738265c48c20a7d05ee85f74dbe9480d8bc687e3411060b0d0fa050036180217e10f0887d02dfeb0abb0f738225cc3e957f5844199fd618e616e70f7385cec1576176705fd8265c48c20a7d3efac20f43fba6df59a3087ca29beb176306025d7d610721580aafac55cc2b6e088f1d5288db452a169f586008ce74e3eb1de1050887d02c3eb097d337a9c86410e615cd0ee687f0c3c860882b37acd7b412f946f58400835843ec21580b57ac25f418e617d305e98220c172617f2be7ac23242f3e080f069b85f22e9eb0c0104be856e4137278f5a98c8220ab1eb097d056c85b64d7c970f5ac8a9fdd42cda431515705fdd61496697533ba820bc2f3e5975052f59dd610021e7d3aba82a642d321e9904cc87d5c12ee0d2f045785a7472960cb51b255d5d683aa457506229b1d28aeb09df0b4e85f7ab2eb169d20ea5a5d618020c73354291f14c7d261d5067d85bec2e760abb0afd8781c2cce0c5704738ab843e520a090f9e885f410fa0be905ee9aad42fe56c75b1da87ca42bf61dfb05fd87fec2e7608bb055d856ec19f61fc70bb385f1c3ace0cbb0ecb87d24c3aa09711bc09ced416ea0c73260a85d545f5573b5be0a8322c2c6963b58600831cc12d26db1055d8341c3b8e08e704cb8295c55c248353bf282e543b6a44b5354298fa414121f3d30ea82fa410fa0cfb05ee85cec2fe61667355ad0ad413a21fd10fa0825c4996942b584be820cc3f160bc3064e532d612fa088304469d9c2c96b1e8d0636512d6d3aa79d5245a8322c508d48b584649e4d42d3a08b70f0785efc3ec609130f6d8276c11960acb0b5582dac11d617c9042883014140a08f9229a8235417de0bdd04ac821f42baa1e3d21ac514d6198a71d4bc9ac200411921e7d0407834dc197e0abf0fb18244c3db609db046582b2c2d560b6b047582c6c3b3617c9042883014140a08f92a1a995542dba092d0fe08560c10195435846a82f7410fa15d50fa9878f4fd3148358600825f418e61ddd32aa92054a7324859043e85d242eaa170b0f9e833ec15f61efb0b9d822ec3d7617a70b7387c1c18ce1d870576827b48fca1e210b86981c2f3ab) (ReplayFast.packedGroup 6 0x330138f88dbe2ed8708010efa82fd44c3a7983049c85c842d094ac38400879f44c821dfd0f4682d3414260bf504169e60c2e42773cb261dc60c196a61f0bc61c25ec3af6173b055d857ec2df6509cb061c59743f7a7f438bb38239c19ce4f438b9d82aec3d760b3b0b7d82dec55055b43852e92f72d68716b90ae8949742ef216c30bc250d0e12fa17e532388213c13721f090abc85b942db20a3304415650e119208130f6d8232c2d561dab28b85050e3c9628010b4b87a5c132e1d970b9d822ec157615bb04bd833ec3cce171733ae87fec2e920ab90504878cc3e520b1d04a8826f42e614443846c859442e095843860085cc4166209d10bd087ca42f520948bfc1c2d2c2eba4b1d3b0294a0ca205578386009a37412f947838f6182392f707097d0bf187d641a0a16e328c18310c130e27c1304c5760e12c66868b6c1c57442d721e090ac285d249cd21e46bcc1c20042dc22e9d0ac05260e2d721f40b8c1c3114c81151838bf1977942dc541838bf185614170a1eb90ef153a0e188a4b02bb41c5cec15760b3b2d4151a0e2cba509cbd41cd61412f55a838b7d98752d5070c730f4a8265416e95283863987d7411ba16b70b57830fc15fe1eff043e85d9c11ce173b055d82cec708e77f8b841c3124be060a48b041dca6418014083855c9f732fe070d112e2e57c0e100208c90bd887ec458615703a0cc85f22ce070cbb1b369f80af60708010464857c47fa14b0399e08312c860553038efe856342b0143038400879f4449208cd0fa6877d417ea15810ac6877f416b608cb0f6d8b8d2e207224926fe5440e1802204b31fe9a7f2fc070b3b04dd85cec2b761f1704f3947f2cc071f4d0f4696922f4071d9d3c665680e1a22165d3c665280e3cfa500321fe8232c3e561f1b2c0188144199615cb05658772c2f360cdb36fe5600e10020a49046685f046ee150038f3e9bff411961edb0fed94332dffb1f4b102892ff419360a9b0f658272c2bb60a3b386652ff6100208cd304487d32c7fb175d237c50ff63cfa0b9b05ad9b7f6ee7a1dfca6fec20043cfa08cd0fa6877d417ea41fcacfec3444c89169fda5f285d2461fa1f28a8fec29745582543ca0fec26343d1a3b40af7ec200411920881064082a0411220c91054885a443d220bc904ab8235c3fae1637055b87adc3b6e08770622903f2a9fb0b510698877442f9a1f2905aa820f43cd2167d0b7685ab281fb0899365e8292cbcfa597d054e9cdf41a6e0b5d0bce82d5c116e08153b8a5cdf6fd7a5d7d05ab82174677a08b6aebede5f450020bbd1ca185b5c102a38bb203e5e5f614ba4318acbed7ef43c9a417d068a82d5c133a7ebca0bed11f4ecfa0b56af3ec59149c3a16d6a73ecefcc3fd5767d86a2834ccb4fa28013d3ed2f94fee95a7d8b4b8265c3b2e47c50b9d82aec2b7608b7067d87fec2d3a38bb224c8c6f43bad447d86a29fef4102a099d1c5d901f42dae593d3568501f66ca239d0bfdec2674ac515fbda7de834dadf7b43bd04be53ef612fa6dbd0f3a855d45002169704cb85cec157617271c658bfc4877b708d0f518350c3b996dbd86a28bfc494320abb045387b9cdd7a7ebd3a9e8e32ce11a1e89040a85b64ae797ebd8f729ff844fed6ebd84be9f2f41a2a0b570f4e99cf4116e0c8306b1974f411061737159e857d4e1b17cbdb8468320cce796cbd84b08292ca17a78bd04ce8344416ad78bd868882d5c102a48bdaa86982f4939150bd8b88834dac17b1e7d11248784c3e9a15db0fa18bf92ee7b1e8d0fd655cf6e8a209d6b39ec25f43c2649c90f6d82d0c1196088305cd824343f5a0a8d1bda574f67ae20a0d0fc68ded2ea7b793d05ab554f614aa4df50bb18e9caf27b4be52c8a564f62eda2ff10b9b987743c25513d855d832ec9c79413db4fa88574dfea2380b71ed183414f94e3d86008278410221f40b31ec79f43db62711040087b6c2bb608cb0f6587d2c12d616790f3c828e479d94c3d86b1831647dc1543d8fd9960f410e5443d865d8812ceff1583d84be831cc10a6179304418774c2fe5403d94eb8e11affbb289d1c2392f72dfbb0b5b046587b6c2c2557dd8f6d8576c11961ecb05ad825ace3c94bdda7fc8d102e7bb1f6d0aef54f7689ba0b5ab1eec232416b6175b0fad8232c15961ecb050d87b6c15d609ab0ada8dea42c2549dd869a85a2c84b151ddba7a85de2c3bb1e7d0f6d8276c11960acb05cd82d6c3b361fad0f46877f412c62e20b56ec2324108a3cc111e0909643db617c905458232c2de216d11bb6553763d6a267b14a85137611961edb2c6ec7d8c2c2568dd8b5c87ae4f1e970dd9cc5831caa1bb16c505a258376bd6221e4a06ec5f8c17f60d470b0b87ca43bc608350ec259d762fc615870ef3885d2b6bb0bfb06a387ca4106a1dd105c258d7652a2569d282e856d2babb0b3d20cc85bc413a60ce90668963328abb08c90fca85f24167a4199368e8274c9b39615d84649b174bcb97e5d84649797611a678710f599fa64c332671d304e85f242b8a1ec50ada82aa47001525d84be8561c3dce4fc10abc5717697ca6c9cb62ec232452a2569d0ada831542f920b3d20cc85bc4da3a09d329ce5417611921e7d046987accc33217c90fca82d143b265acd1b39855f4b73b09f10f9c5ae762e8e0cc7046282292a73b4d9d06748cc7419a21f38aecec2634db3b08c10ac053676100229510b78856d419d20cd10ac09633416b21fb10f6282e2411c21ec105c68760c2f5a096305e655a763cfa46f50b3c9cec4100216791e529d7d2e53b1dfd0f1c820042cca0ac304d085fc2d93b0d45387a8a0042d2e09970ecb85cec157615bb067d87feca13b591d0fa458276100208c929e6821943d421f69040e85fc2ae3b6199338ec2004168a53cd043287a842fe14b1d8afd82fec2e760abb328e50c76798231f1200e5747691321f48b68ec79f416b61dfd04e994c12ca3b1e870f8b87b9cf9f1591db6d897262d23b0801046487a94deda7aed230e82a443d22561d045b53876798231f11c9855876127a67e50436518768fda)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7d0f1e825b42d1a63ed040954dce188a637384b6922f286e71fdb0b1d887c411961dcb0fa585aac15567b0311185e5ce2fca46732f395a5ce19320aaf0ad787ebc171e72e32c398e11abce70c4531395b9ce12da5efca739d6eccf1262956ab39c55b4bdfa4f22a339c79f413fa15fd0fdb87a3cd88a5bb30b67589ce10021e7d34398326415320aaf0ad787ebc171e38471d4b961cedc460cbab439c79cc12da5ed53ff0541ce153a099d265882b3c3d9e1f4f0bc7900f2ef670d4523d99b6cacf6717110fcf51ece3cda17113f6956ece3fb6163b11658232c3b961fe90fa582aacac215db38b8882cbadb6755b3044c97acaeb670cf90ac2556ce6ad27eb3049b87fdc173e0c3f0b1f834fc117e44510ab682f7afd6760b32f59c79b410fd6eb390d3823243fb60c3b0b1d8232c3d961dcb0b55827ac3fd61e1b05558a5443daa08d30ada87e542f9216f10fc49437418c978b384648264c10aa0b630f0587b74fe3160b3bf99879b414fd7f33b29987a248a664733209994ccaae670aa70add82e1a8e670c730fae82374161e16af068a9830aa667096d0b2e879b42c1e1f2f0f3f9f34c197d7533860097b4c12f96533bc99914ce3cda1f36bc99da4cc3cda160eb499dc4cc92671e6d0b9b5c4ce82667e330f3687efa82671e6d062f5f8cedc661e6d0f3f5b8cee8a26a333d19825b41a9e623339005e8ce141e156d04075a8ce3c9a41d339008ae7cc46767d3151b89c3cf0660bb30ed99f104178a08cb050d90442f0671fdb041d830ec11960acb0f6585aac2b560d5b0f0d8576c52a20c130fb196a42cfa7080104c982ecc3fb60a3b0b1d8232c13961dcb0fa585aac10560aab14a8958442d821ee10f90822843f1217b104e28a91c3cda0a150f8f5074e3cda0b4ebf69c25b4197d5ed38ecc89e92dda715d521ac53b4eada66be2bb69c3514f9a556d38f3a8a00443ca1749375885a5ad5a70c7305fd8239c73821f5d046e85ef2f9a70d1526295734eaea66a11184d9f14cf56154d38600825f43b9a480d0ae65634e18e61f5d056e859f4141a17670fb385cec117616e70ed38fcf4a3c15753984d8cffcbd623910bda9c7914d2615b5385ea8f6f2d6a70c01067d85bec2e760abb0afd875ec2e620b3126a9c35443ca23c00aaa9c5b3418023ebd05989654e10c21f40b4a9c31ccaca61f5d046e9b94cfd261fbd0f3a9d14adca71d750b3a9d14c2f795653bd29859d48b2639c0bd29c25f4b32647930f3a8328c3d4657f4b129c7c641a2a1748be29c20f42cf95c53853e87ba46a794c53af899e4f2e8a751e304735514e114e4492b229c265ccb2544538600825f42e4e0ca7055385cec3d7615bb059d85b9c3df60b870fa085d2418c264590bbc51e4ea6267913140085a5c132e173b055d85c9c3dce7a12bec9c5b342e4e08a70b9d82aec2d2e659394009304a8b2715fb2b8982feab32779133e495a64e1356549311e05c64e18e6162f0b57831bcde317e93863987d7411ba16af057f87bfc3f7e087d0eb685d9c11ce173b055d82cec2dce7492a149c59342d997c93af899304ccfea0abb3a49c229cac2554939f489b942c9271efb3b095124e3dce5612bc49c2d6c3eb60cdb046587b2c3b961f2b04d58572ce1055f138aba8a0042d2e09972b89c5cec157617273f715ec4e3bba0a0d0b3e87734776a08e6a989c75b4cfea4c133c8982aec114e7a12a689c7774141a09ecaa89c31cc1296164b0bf95e44e19763489055d82fec132e460d12305844e2bb61ecb061d90852bc270a0d1f9e9f5a29c271615224c5d84e122a5d1cab09c25f4d82664593d09c300412fa1dcd0ae6858343c1a6213be068220a84271dcd0ae682434b8896c13af718300298270bfb04738265cdc7a2460a209c3514a7c61e4f068885974e0270c0135f18277cb7c6443d31fe92c74157617490fa4875ecd4324919318256f8e164673e2b5f1c7db4c1ba5314b9f1de4f4f4f953e3baf18277c87c7099d3ef1c2c8cbda95de386398239c132e2c7cbaf1c79343eda5e51260682aec197608a720f19fb8ae3c7344128f1c2aecc3c708a73f715078ee3ea0c00bf71dbef471955ee38ff0824443e814ee3b86e8ab82edc746f50b3c879e410020c49052487a8417821580b971c20043cfa0a991d4b50b8e10021e7d327187dd4e5aa08ccba71c2d8c18160a2cb271c20043cfa78a3064c82a642d321e9904cc8335c12ee1d770417830bc3c5e0aaf0f57856bc3f5e1e0106a29258ad6c715fb05fd87fec2e760abb0add87c5c3dce1d9728fe5358e12fa1f59124887de42af20883055c85e0cd7394963844c9798c3dca1e75052583454a8c55e6385259ba8ce4c638470688832ec171e0abb040a8265c50023a96b931c3114f8c664631c8d8273af8c77463040a82e3cfa72364aba31ce52ca8c73a9705c75918e18021fb5063a8352c50021e4b0b4b87a5c132e15970ecb8e50c2e7608bb055d87aec2b761dbd040387a1c188e17e704a38285c197608470ffd9460cc3460cf927989060c2f2a15d10ee887f443b9e1f410f9487dc43cd161a38600825f488866b430fa05ba8e16965223062287d8c53d609130b9a822d42f2a0c5504ed8576c14ba6703056587b2c963a092b0455821c41492510305c75e28e9e46170f06229c40a91470cfb0ffd91a0aa1471e7d0f4692022814708010f3e87d2c16b65302a791c31e4c4461f15041b85bdc13ee0a2f0acf8797c2ebe0adf044c83514188a752305258f50c9bf9752384b0834cc149640f10527834549c4617e50ef282bbc3c3e41238b2e9f88ef4fa32813711cd9b450014e23a5118232c17360b5b2a6a8272c15361ddb25615288e17560a1b25c05488ece063846b111c2004119269c30f98822c419620ab106ab855dc3dee0bf706878323c131e1601058082b243d9245c30f448312c11320d45062290c3412c279e904b18244c3db615db046587b2c16b60c3b040a876cc3ea65a510f078883cf40545c38b3b87c641a2a5a02b4e1d930c9d0549c3840082d3419427983066085b04125a) (ReplayFast.packedGroup 6 0x42daa96dcb894b08642dbb1b9859daf9b717e30b569f92c15594cdb8b6c8cb2c3ef154db84b697b22c9b70d113bc55136e18c20878bc6ddc96c12c26e5b2bad87bdc2c5e0b9f06a28292c5a7a20510b2783454b735575ba9ad82fdc12da0d4519e088144129e0d1530e454d6e12fa7d5b06819796afab70c0104be9796c2b321d9906378200c3c066453055d8561c3bce17e306a289db43af20b150ad15796e1a8a445ab72dda46cda354e5ba71e9e462ecb70d45058a82dd4588e57cabd2dc312cfa355a5b86b1881c2d4b7173118929392ae4b70a4b202d9816cd8b64c5b31b98253ad8b7691b298d5316ea8b663730bc75516e1a8a778b222dd616c3bba167cac2dc5d9c19ce173b0f5d82dec8155605bb1b98593a80b71e8929cd859743bba167d0573856ec2c4e0d45068a9aa0ab7376a830fe38309c9e860a26a9cdc25f418e6729b04818340c10c60a630b2e9566e3bba167d0bb387d9c11ce0ce70b9d822ec15761ebb059d857ec3b4e16fb05bd938f4155a1ead234187c341aa20a75279582cc2e537165d0eee859f42ece1f67047385cec11760abb059d857ec3b4e0c670ff385bec9137409b2d8d938f41a2a4682a04dc300412fa0af50f7a827d43ffa0aad0b56827b416a23510ad8dc31bcea656b1bbbc087de296375efd0ab685cdaa637165d318dc2d5c2cee7d1b84b688924cc056d1bb7399646c8a36165d0b3b5946e12da4318a28dc25b4c811791bbc9582d3ab237165d05275a46e883617d70b7b820bc133e0b5f066f85e7cdc370a4b0f3e825b4d8362bf3046587d2c16b67c1b0efe92ff451e20a9b2b958afc2f8371e8d1ea187d32d8370ae105b08238440a258210fa55106e10021e7d3bf582a643aee0c2f0557856bc2f5e1faf37f557fae149672e2b7f5c292c1a8a3a96bbf5c79ccafd75beb0fdb97bf412da0d36adf5c79f4e3d609fd0f47876fcc7d70a4b3622884c43fb6163b10f88232c3b961f4b0b5582aac52a20c493d819622ae3d7472b04ef8203c3f3e16bf0adf82efc165e0c0f0aef8292c1a8a72eb065f876749f960abeb975c200418020c730ece87774157e44ab35d5989ac86961e6f11a888374ae8215ef0f0a945acd2d64f2b0b9d87a1c2ece0c7d0af487ca43bf608bb0b3d85b1c3ace17d1055e9bf9416421fa10bd08562c633a15790b7282b045a02171f05a1877c461a27930b4b5c354412aa177116d8545ae1662097b05bd85cec3d7615fb0f038559c2d2e0a270673831f4e4d61f2937f28f592e4d71de90f748ca52c4d70c0132988e50cda420c7d055d878f419761ee70fa08c26c2ba2097b0b9d8791c8f56171f0ef88c6f42da61fdb04658216c14b60ced060e51eae17aa0bb92aa59c4aad7570c0104b090d2c2bc21f41059d87cec1976173b045d82aec12f608070ad385d9c2fce0947050b82fec3f0e1ea7063e95aaca9fa1f29067c857a4fa9556ab860085f8c3f920d510698876843e821f3b065d9892c11760abb0b868759c3d4e71b10be6953f4c8a144ab8f2887c34182230750b98825ec2e7616a70be6502ae166217312f95c79441aa24f2ba95883002ee570c830efe55cae13960a831e9e51caeda560b61047098cacea560801349585602c6570c4b2e95876743c1d5d2bb0909e452da57752b052598dcaea57096d3ef1554ae136a295111b69bf2af257156d2791564ae1572492ab495c25b46781492b85ea82392e25717870f239d6cac2570d45058a9ff7455821ee704f382aec2b76344104dd8e11af457157514009ea0c1a614a2b8b3085732e45729513b71548ae10021e6d1c5d8784c4cf65d8305d98276c2bb62951056587b2c3b360d5b045582924176209c10be0824b4181615dcb7e5c79b43c254fcb8f369dc52ef976f4b28f055f2e162a67f8b3e5c77742cfa1767047385cec15760b3b0b738229c83c65e12bee5d472c16760cbb04dd85cec157615bb0b938569c3d4e09e71f9e85f34a3c151cb860085f8c3e82309b0ae8825ec3af6173b055d8791c182e08a705c28acf43bc54acb84be831cc1a060863053185a3c2b7e51e1062e828343bba15a70ed385cec11760b3b0abd87c9c83c65552b065c30042d6215b10ec79dd2ade971da727a5cdf042cf9774b8eee83174141a15ed1a3889182b6970b5b0fad8232c3d961f2b04d58e3c2869734250f375f52e1a620d510f94822f4106a4182aaa5c25f418e60b512f048338c15c608830bf985e2c2bc61784a0a5c55b485c57e4b85a887b8abc9779131c239392e2cfa35710bb38339c2e761ebb0afd82dec94970b310b988274469a1624b859d832ec2e760abb0ad382fec3d4e1f29041e85f345f69784b8fa08fa0412f5684b8f9587c6cb005704bbc898e11aa09708010602857043ff17f8bad2c82aec2b0e1ee726b15de2ea0e6797338c5832d4102a1e4f056787b3c3e9e178f05c78333c2d9e38472b39832ec169e0abb3229876742e9e096d0b46889243e99718b8f3e9a22c13fa15fd068987edc3d1e086f0b7f87ffcd88a16cf1c2387f6c2c7621f1065d8232c3b960abb0fa585aac1556099714a88312450027b0326069622e3b3a177eb445c200411921e7d06399a5ccb8161f75047a833d4146e1df70497820fc3c7e173f048085df43c9e174d1c2387c6c11360a9b059d832ec11960acb04e585cec157616ab04958766c2fb60cab051d85d9c17f6099714a8829241766280104388764c11521ea90ad487fcc10161f290bf9878b4117a274b0eef5702edfe60acf0f6787d3c2f1e0ccf1c23959cc19760b4f055d9914c3b3a174f04b685a34e5aa1f4cb7f9c25f418e649f335798340c3b46086306318298c2cc60c8f1c23959cc16760cbb053f85cec15761ddd0ad387ab41aa20c452dae8d0942edd49f3863987d7411ba0ab7068785abc708e0b3b0b9d85d9c3f7a1d9d04bf90dccf2295af3bd8183122d5e71e7d29b982e8c2f461daf0bff875f42ce63847059d832ec2e760abb0bb38265c50024c0d0ece875fc8ee60c7f0ab68204c13b615db056587b2c2fb60c3b1c3851dce3bba))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6cbf73d30f4cc795ee78fb183154a8114ee7b5d385e7c137e0a4b063c83514fece53a728739a4c43cde70e7065f9bf2c3cda1edb04ed9760c717608cb056582ecc19d61d9b06ad9e99ae1cf1ddd2f255439e12c23847223390d2afecf166d0bb6899ec197e5d831c5d8784c17661edb04ed8576ceab208cb056587b2c16d60ceb0495823ac3b360d5b04559d19c1a9e29513d33823e41192416729159999c14914167840098624100208c918ce87c843f1266678438826a456397a6784008d094d8ce426718ce85c8411422b00a133c20043d820cc104965b19e181671f110385d19e3d120d1125f292d5288cf0cbb055d93b8c55c20c3515455c19e3db615db046587b2c3e960b5b04b591bd463d977a785459bb4aaf4f0cb50b5a824d4c74e4ba735d3c7db4c14d4ba7840a83514a74f7f0306a758e9eeb4e65a738138353c17ca0c530af75d69e3eda0d45209e5969ec256166d06a29c09c1a9e15e505f285c7c2bde45271c2395a9c2f660c973d348bc82ad4f0b530fe997814157d7aa78f3e82c4c2e2609730f9f876fc3eda60a70f72829d4188a58a704b09594c2cfe1e6d0fb1982c2b14f0a4b0b599e09cb7661e15050f5829e1a8a171138f15fc9e3cfa1e4d24138344c16260c770ac7821bc2dbe1f3f0b7f87ffc3bfe089906a29f49a864f176d32295f49ec84e1ee52a93820542cba16ceaa93d189c102a4e26a293c2cec197609bb0b9d82aec2b761f1704cb8279c55820873357a87eca9c4f16cf06889589e97ca7027387a5189e5002169704cb8765c2e760abb0add820542fca0cfb065d87fec2d9e0a1f06889d84ac84f0c45052594482f04f0d150b675609e2eda79132e695209e3ce667c6b813c3514ef8d5027940085a5c132e1d970b9d82aec2b7648a2bbe3c7a241a227f82b3e3da51c3d6e170f04af8311414967b470f44831e4fa36080104b688924947609350b9a85f94e98e087f37e587b6c13b608cb056582dac19d6086b047582c6c3b360d5b296382dbced860b4d06509428cf30609632f7854b1e10021f05047c8a7ac3ec616c130b89270ae98f1fcd34635531e18020ad90fac87d042ba2712ab463c20043cfa2d510f6d8276c11960acb0f4d82d6c11d60bcd3f4487a34d68d4747842194772f68f08cf040a928ead68f0ca10efe9e60c2d820cc11a0050d1e3b720882bea3c2aecba8f0cbb36a3c561c3dce7946baa3c282417d1554795b29ba1aca8f0d190b0c87ca2f28f17792bc187de2d28f089933c3859b42eda5efd279191c1c17be1e7f050787cbc18be0a7f0fdf8217c3e6e404704258a004177a169704cb8765c2e760abb0add833ec19761ffb06229611af08f518330d15611e947608150ef282d3c3e3e384727095011e14960c45251d87b94102a0b4f06a2967f2cf0f5b07238392c6cf2560bdf0f3f8283c3e5e0c5f053f87efc10be1f3728c387b9414964a3b0f5a834543c2a791b0ef7978ecde0d5187863c835149d0e0b4b291196d0add0f0bd514a653a1e149666872b43c2584c9b56687b04387c7ca50e17e53b838a004188a4f06a943c77bc188a651b140085a5c132e1d973b8385cec157615bb040a825ec19f61ffb05a79610c5ac960878ef29dc1c50020c45328d5bc1e40a24e72a783ddecc863177079ca1825bc108a4a3aa383c255cf256160ead83c300412fa1fcd31dd87b94196a16b50b9a9b9cce80e0b410ba085ac43d6209b10b478763c1a8a6c07040a85f943bca1e77047b82bdcde760cfb057d87bec2e7608bb0f5d82b1c2dce08c70ec39081c4bba0882a103c25f42db234650fbc5b01e1a2208150f3b5d01e18e646fb0f4a826542b2a0c370f7b858bc173e08df0f6f858a4dff609613d2d5bfee102a17e50ef28593c2dde091f06a2917ec2cba0c01194082aec3cf61d7b184d82cc42fa21fa139dd87d94774a6252a2fdc25f416761f3b04dd85cec117615bb0f4387d1c2d8e09e7337d8220c2b7247830bbc59bee99b6097ca37dd6bec191e4afaad7dd43ec131e4afb8400879f412da7d1b16a8889243db608cb0f4d82d6c179a7e89065087a346c921dfd066085b04e1e150fbb4bd855d43c960d4b23bd824dc187e08150bf287794df75477b8600831cccaf617f304cb82aec19765d7b04c885644f4555d7baabd83444708e757b840a85e3aaaf74ddb25ed595ee2d6e08150fa7834448e65697b8639969ec3eba08dd0b5b85abc187e0c7d0bb385cec1676467b040a87d3a8cf74e3d06a291ccab4f70c013bdd87a24f0f609910ac8835141a220d310ebd85f94157615d70b7d859746bf9787b8bf287794df760d112fdd855dc145e0d4504b698722bf77165d3d065beee13de6d81058f5deee102a1677052785d5c12da4bbb04b098c6a97770d4530e45ceee180217a1160858eeedce60c013b9d91cec3e6216b10f14824a413ee168f0ec79c6ec10960c45251d5c6ee149664bb335d9daec3cee4a3b042287ad4f67576bb868a83444d57566bb84b092aec3cee0d15355dc777474794abb85b088144199616cb0ae58b4f415961ecb0ee5821143d6a78bab25dd7cec188a6e5abc5dc78ac2f36099b066d82f3411921e7d04b69400ca2755f3b86229f46ade770d15068882522ee770d57041b83114d475473b8622918eaf67708010464879f412da500334258232c2c561e9b05cd82d6c179a1dfd25019b5143d1a08e90fa687b4415360aa117b6544ee3bfa4a0336a2823a43da15e3b8fa58572c11961dcb0fed8336cb4a1463bb91d8343c3cbe6a3b8525928ee8a367d1ab91dd40ec3e2a16f705178567c2ebe0adf321d9b86c1a220a4eb21dd60ec2aea783ba5ed8a002b0776e1b05279646c1a2a7a0ca81dde36c10961e750aba8792c1a9659db04b091f6c3dee451aa3edd376cdbb64bdb05fb9536a97b716970ecb8b8942e7615bb04bd87fec94956ddba2ed9146a9bb70baf38c95d76e18e61ecf056785fca8bb70c8f04c78a002b3b70c733e8d855dc3dee0bf706478263c2fe6169704cb8765c2e760abb0add825ec19f60cbb0ffd94b6c9c7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62cf047f9ad3c959f16bf3fa787db4e8a562cfa73b879342d3a4ccf39a79cf8a999f17e30abf82dbcf18663e930ea833ec2df6173b055d857ec174e08ed13c15fd3e18e61f5d046e823fc2d7e1f6d0fde59d3e119e1f4f237b8353cd69f169d30ae52d3e49226b1ab9a7c30043f6a0c750f3a855d450021e4b06a5919dc8fee16970f4b8265c2b2e1d970b9d822ec15761ebb0add825ec19f608070f438311c2fce09470f338285c19761ee7042387fec9a1e1dbd04de82674149e16cf06678cf042d3a4cb10bb69460c169e6121273e899ecdf9667e50f6d8276c3bb608cb05658272c1a560c6b05b5833ac13d60b5b049d823ac3b3617ab048d9da3cc31e1f8f3ca39868cba1e0cf905c287f443ba215d10f9487d0416e21e68b0c7c7d8cb86d418f8f3e9844c11a6671d0ac99ca72ed1f0c0104be9ec3c2b6a6f0f32478313ceaee76d70abc8210c110609c30f618be1c193a0ad90f8487d02c91f08c9244785f243f2a08d3338e5223e11920cc90b6885a142c721e39100490962de1f08f90fc79e51cba1e430f3f2e8313af61f1e3525879c75c189d4b0fbabb9743c861e15d50fc750c3ec3460ab91b885743e12fa17e3331b5343e1802097d25ed82cc42e6208d104ce8293c169e73f70b678333c5aa233c1133d99f943db609db0eed8232c159609cb0635833ac16b61d9b0bd58246c2baa168505ec855e42ef21f632e1b8210c184230e9044187d0484b20b4305908c742c01f166d27fb855d45002096d29db53fde12da0d450f369c39c197d47f7a33b826742ced5bf784b68cf04afba1e12b9fbce50cada61f8eb1fbd1f9c5aa143f7863995544b0b64e4b26fbc29f43fba3934aafbc26743d3a0abea2fbc5db4d5a179f78fb19fb9c122569f78f3e879ac12d608cb0f6582d6c2bb63aa50efe5bbde15aa1664a77bca544b86d76f786459778c3c7a40c0a37bc7db4e9ed7af78464879f43ec66b770f598575461d216850be48230c167a6ed72ca15d3def1ee0abb04cb8a004981978f78600825f4197608a70f739c85c2b9a1dcd048683434c4256f77ae1b99ddc3d661f530ace59dde2e665d7718285edde2b6a0a0b282e5adde119217333633975dc2b6a09d528eb85f22baef0c55212c5b5de3ec6179510385d5dea3ba1f78aabbc561c3dce38cb390b94772b2ef0bfb06138239c132e0b75193987ca43e7a0c8b2ef15b9de8dea7ee6a73bdcb942b3a16d30f6a978128cef1e7528135e9de19766e2322eb5a9dedaae084b0fda831d43cea157514008792c1a9616970f4b8265c2b2e1d970b9d822ec15761ebb0add833ec3d0e0947050b832ec3dce08470ffd90edc2cda6ab73a5b9aedab76f17a93f585aede708e5f1339dbdfc9ca76f4bdb0f36832fa876f75b7043787cfcfe4e6ba70edf5d6de100208c92b5b822c419620ab10ee4855dc17ee088f0b0082c0415921ec93c669fc9c83c6080eab5bd6adc3b5e093f3f939779ab56f0c45395b5aade18027cb704be5cade1802097d3d1b932dcf96f0af50b7a9fc9cbd2d4cb7b25b9d2defe4e54b7aed99c64ac96f3847385b87a24fe4e4a370fb693b4ae16f40b73f93918dc1a9d40b7840a8b4f446a2388b133d9c8acd66e20512a869ca249d1249c8b59bd18dc7176555905d9857bcda6e0cbf0bb692f6ada6f097d0bf19760c3c267e170f6d8276c2e3e08cb0565833ac3b360d5b3d33879bc9ac66d47055c833e43b0a66378b618778a8c6f1f6d2f895e8de145e159f3f9394f9a946f0b2f23418353aa46f47513c6b588de17be1f113e1bc75b4fb255c378400823243cfa0b35045a9df5c2b020ad10b42824e42b421dfd0636875a42f9216a90428824b42b0636f8bbebc200411921e7d0fc88dbe41ab21fc10efe824b42d520c190eb4855a418da0cc30b425375e3ec60804baebc7774b23a29b70b3e5175e1676353d1a4485cec3dd24bc4b8ebc7b542b6951d7842894b5c175141d7856a856d418aa6adcb76bc20043d4208b8bb6bc200418020bd904dc85a143e820ad136ce52b5e165e1d6d0f9754b5e11920cc904d487aa417625a5b17988dbe2e9af081511a887e22c9af0abb065d9fd5af1af0c2704738918414fa0c7327718ab842f16248abfabdb04cc3c55f57b90b9534adeaf0c01065d8561c114e1ee737de87d04e42e4a2b05bc52d5e1802097d057a85bd42d9a15debeabc59142cdd5d578b229ba1adaaf7f272fcb855dc145e1daf043782cbc3eda51573abd87a24ea655157863c9f95ac2af17491dd287d92fcaf08012ed98351414964a19055d8561c4eda0d15050a878542f1e1fcf05e79c804dd661eb5069a939cc9c2e08a10f909a05cd0ae0bb318cb876cad0af1fdb0b1d8232c3b961feb05559605c94d15f9784649265c3b920bf70f478203c3eda4b970b3b82c44eda54b97862598e5c3dca60a6b1cbc35142e2260a7250c82aec19761587045387b9ce40272170bcc9c45c2b9949978600825f4f54e7097057a85bd4bd2f73dd0aef835142e2237b4ab4bc2c442d9a37b50b9387c9c114e0ca7053a825142e7608bb055d87aec2bf61697043d875ec11ce24610f7d829f43e92086917565c25effce1ee5053a9f05c3eda5316af8bc2854189d6f17a58b879b4717655592d8b8313c182a084ead8bc5854122a0ceea58bc7c7c2c2a0b4ea98bc5c44c62f0c0104be9286415760cbb0ac38229c3dce7217228bc77342b9a711704908350cc425711786009585c3af216610fa05f85e3cda38bb04699e1c29c2f08010b608c672ac2f097d390b877342b9a1d7905869285e18460882b90bd916412f952178b3e829f4842f0bdd1c9a5f05e2f3e0a4b068a828543c2a0d4f0b8f857bcf02f0c4537595605e138a1f88b40bc2d6c2eb608cb0565890dc10364a68bff3d5e9c188a67e6b7f3ca4ac3caa1f5904a89fe2acfcf0d33277351f9e3db615db046587b2c16b6096b18f654f9ed74e179eb1f3c79bc197e1e452c135779ed74e09beb6f3c7a0c12594de7b1f49875419f6173b0afd8781c3e5208350ee887cf4ea8d51e7840085c841942) (ReplayFast.packedGroup 6 0xb3126ef9eafcf095c801afff85c9c114e173b055d82cec14f615fb0ebd89e0c72057fffb9dd85f42bfff0c0126ef9eafc3e820b3b230f8c7742e7617070f4387d1cdd7e1f78a9ffc30049dfe1fc9377f8573414c259ff0b9d825ec2ece167d053497bfab3ff1f7b1b72832241a3a0a7d067387aec16f65eff86a285cc2ddff76ef045353bfeadfe0d453b9f55bfe18021dcd0ae682984d9fe173b0bb3829f43dd20d1d0f948322444e21dfab67fc3004167615fb049387d043e524cdf051089842d1ff0d45287f523fe115a1f50b87fd3d2c18cd50ffa33f82cec3e760cbb0b9d822ec1576097b0b938219c2ece16c706938799c17f62381059885cc410961fb50f3a833943d3e457f053485ea43bd9457f925187ca411de09d10af4821143e3a1fbd0fbf859343d3a16cd0ae6822b414467e170f3f519fe180217e3276f8212c3f6a1e75040a974fcee7e66bf0fa09377ca37e1e7f23df825ec2e7615fb0f038791c158e0c17279587ca419ca1de305f49a27c3e7a1e9f0fbf87a74fc2d47bf860082cc42e624f2b04e8821842ba2173b0f94823bc3f761f470efd821143ea208bb304c8799c2c3e089d2ba087a743efd51bf860093afc16620861050685b32dd7f0ca50eec53afe2af608bb06339344acd7f0c010ec094afaf57f0c01051187734144209212e5854afed17e097b0abd85cec117609270b338319c1a1a0bed04f69e47c3d7a1f1cb45fc30042e620a21041082fb410ce173b04938599cfe3e36e4bb9fc30042e4e1f27045385cec11760abb0633875ec16621731279582884bb3d5d3f860087f241152663f0b938229c2e760abb053d857ec2cce15670ebd8239c4f060b310b9885f4410c20a69044e9987acc7f0c0134ef87d049bbe783f059885cc410c215d10bc8835442d9a08ef0f3f857d4108a1f6305398b292f07f097b0abd82dec2e7608bb0f5d82b1c2cce156706338339c19ca1e9f3ccf85f743b6217710fde8587cd9be089d0fbf87a743be2239f375987ad43f114ddf86008288c2b9a08610b3082cc450e21778b4efc294493bf17310abd822ec18ce5edea0efc773412421f78af6fc34342fba09eca76fc8e041576177b0ac387b1c164e08a705338259cf0be0a4b040a9f17cecbe685f386f5b37e3f1a0abca66fc25ec16f6173b0f5d857ec19ce1f29053e87cf4a13d70df86009344c3cfe5d5f059885cc4eebe0d0d2ecf5dd7e18021f41279587e8413a215d10b9d82b942af21f29191e87eec3c0a1f50aeafc30042fc6097b05bd85cec3d7615fb0f238305c19ce1f290ef1829f43e7a15e90ef487dfca13e485f27e55d97e18021e9d0fbf87c74113a1f8d0f9e87d041a1a0bed2f58820847e817c5f86008288cd8bf1dcd0ae685de43ef21661049087d02f0bf1ee505da9c17ad0bf5eb13ccf5217ed13e1f40b82fdb67c2bf6173b04bd82cc42e627def05118292c142a1e150f4f8587cf02e0c010f4e87dfc113a1f8d066687d04bb3f082105f65b67ed63e173b0f238305cf63e599f3ccfc5f74b0e1599f860085f8c3e521de33f8f82dec3d760ce7053e878f43e7a15e90fbf9427c3e82689f2689879fcf13e0a230ae682a34142a1e9d372887a7c2eb61df10b6982b2c2cb6161cbc4fc292cb13f1e9d27e55a27e108a08ef0b5c85e12a13f0c010ec0859347a497f1f860082cc42e624f2b0af48274414421f1d21495ec7ebd62731f0f945ac7e12f617671ac05cc7e1802751f067387aec16f60b310b98820849e55751f853e87cf4f23e1e1504785e47e18021d810f1090a4a923f1e89068a957bc10961fb50aba9e07c843e1f49230f9e30c4505661f855e87ef28c3f0b3b065d85cec1576097b05fd82cc4b76e1730a10fc33ec2df6173b055d875ec1662173139dd82ba46dc9781f8ba4833ec2df61efb0b9d82aec3d760b3b0afd82b1c3af60ca735a9833944f060b310b98879fc3d3e08ef0f3682114fbde0a233af75f7be18021dcd0ae682884b2a575efa73b9f85aabdf45ef06a293bc28bdf6aef277787d24cdde1f4906a288a0cbd620b7b0f9487aec3dd227fea777c5beceddf0abb06a288e02cddf15fb0b9d825ec1a8a2282b577c2cec64425c52b977c3004167615fb350650bbedf961e6d1c5d9fdc43db609db0aed8776c4cf64e7d397299f9411960acb0f658272c1a561dab063582dac13d6171b0f4d82d6c127608eb0ecd82b6c1156096b048d823e41a8a6e6f26b79f9badadf0d150467535be1a2a5f170f0a8213cc22608d304c590964c13a1f950ae28a7aac2df1de30bc2505bea99a1dfcbf37df85cde2d5e6f8b22875badcdf62af0ada82e54b85e4fcf353785c64113208ceb537c31cca8de08dd066e87d3c12fe615d044f82424b1320b532ebb551beeb5e702f05b7855fcd50a5daf064f82f5412121749067d85cec2bf61e0705639aebc131642590f1e822a47ba61f28b5d7c79f412fa0b530ba985b943bfa17b9358a576befc2e7e2f0f2685672eb5f08cf0fc785d3cd4ee46f7063c8353ce69e615d28d7c25f4189e0bd5055c82dd4b2ee1fc7055d85cec1976158736a3855e4108654c73bc0828cc5f0d62af8bf493f3c9c5e1e4d251d85a74dc5e5e2f3f178233c3f1e4cb139a795b3c189e0bd5055c829cc1916452f0f5982d4c15165e1504b1877d43b0617990abc87a1c2b0e173b055d82d1c158e1697061382394ebb60b7506aa87d128a5f08c90f3e85ccc84b20ca9055485aa4c8da096336f35f8bee05e4cceaf17d5b3cd79d6e2f9fae9e7da9c5f502f2d17823fc2d7e7f4f0fb69fd0ab45f702f0f5f82dbcf85e4fcb0abf9aa14d85d7c2f8ace970be3ea65e04b617c31e4e42e56cf064f82ae4121217792c17c5d243b0e1ebb0f7d5c0be8cee73e2a817c233c3f1e1f4f06a787db4d5a27b52a7e7c2a749f964a3b3de791f3e2cba5150bde7c7afc173a157eb5e7c23fc3ade1f4f044f82ae417aa75cf054e821749f96097ebae7d2b3c3c9a792b0b4e825fc1212625330ab833ec3df6173b0f5d82cec168e1d870fa29531c2af156cfbf0b82a74ce9e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9610f8285f443b02cca0d4b0c29bc11f26d83117287d8c2dde179506027858610020c010f3e876f43ec6ba61048fbe98414de6d833ca387d04ba1e08c10ec285604af06098d270a9dcac969dfa61ae1bbb10374c30c0104be9d5dc12120ce50fb282d4c3d8609b90f598220c3e8216930fc1825c42fd9fc618fdd825ec19f661d50ba487d243e761e090484825c42ae208bb048f85bbc2cf60947050b87b5590c21f057430c5f4599421630e430c232414de08f920c1823442f2ab3a10fb1856d43ad20c05055483063bf430c5f0eee85db4c1861e3d41d082cec3e76173b045d825ec19f6167b059885d243e9208d10f04855c42fa216ef0f828efcd67431e7d05b582e6c16b608f9325a905bb074361d50b7d82aec5aa21d7b0f6d82cc4119608d10f4d82e6ca5c9d5a185a59d96b2b431ddd465093a642ece768304737e68765420d11233ba26841646a9a1868a83514b8b989a18b8a99c0cd6c60d4531fe9820bc3434e3d6f5087cec197629d70b9eb1a83bd430c73271e82cec197629d70b9d82aec1462080705fd8265d448217f2e350c22ec1576083104838e08535430bfb0473b890355430bdd0b5e926643b6a0be8d950c25f418e61da304318298c191e15af0fff82ff4180617730679834cd8941cca1857c87d4319431fcd0eeeb57036943087d0f9e878743e5216710af67128614960b2347e0829fc9e4633c11c5d85a7416fe0d11060085f8c1a2a78c331f4bb60419f60afb0b7d87bec2e7608bb055d87aec2bf61e07064382f1c2cce0b170edd8301c3e0e15c70f138319c122e0c2704738761c17ce15a3789085f749bce1f29050487cf5f2420a7d06a287de42ef2d8215a90827a42faa4b155c10821e36a430be9761082dd43fa24f2b046c88dc411a9f921860087ed42aea1dbd05f485cc49e560c210fbc7c4861002e8210fda855d594421731059887ef411a215e90f1e87ca46dca2d5133f2859c414a20b2104ed831b4191a1581056582534a1461f630bf68356415b616930ec172886137aec2159107c8863fca6e2ed910c30043ef217796c1085fb41aa6b421056c877943e8209b90b4f7b0862ce20971230c87ca49e560be8da10c30042d260d530f5982b6416a61f410f04ae0862cc20c9cec10c300412420c8cf410c21f41a8a1f3d0fbc85de43e5216715fe082dd43cd236e53fc085ae42c69bfc1860082d5412aa5bb10eec824842fd98fc18eeeb8f05f782da410f3a855d42eda63e935a9bb603f783176d271e82cec1976173b055d8569c2ece0bfb0f5687ef41aa22e44f1e0f990416fda3c18bba858dc3c5e0b9f061f834fc3fbe0b230b4e9a9db9b830c73233b85fccc79a0996eae0e9b041446c5c10591b9d038b830c014ce08264417220b234a606670612fa0c7358e08340c2be61df36d206c7061802097d776082bd42dea0b9f061fb7b04164615deef60c75b47cda0accf760c2c8dad82f6c13f4985afbed83b0c10fcfb6503ad830b2f256b87c44f625a6c18639a730411ba16b7055785abc107e0c3f057f87bfc12fe087d0bb38239c2e760abb059d8229d7982f0c10b5f6f3063ada400d2c69673061802c4c104c882e4419ae1e37065bbc30529830b370506875b462c1c4c1cfa0830bc2c5e1d9f05cf8237c3dbe165f586087e7de183169d3f936c3063ada167d0bb38239c2e760abb059d85b9c114e400d2f0967d061802097d66a0bf505ce829b41057a85bd4c46e15def3a0c25f418e61f13064982efc9a261d6d387f66d061802097d6ca087e042c821e03059792b5c141a2461055d82c9c2c9a5696fea0c25f418e608630531856fc3ada77cae6a0c25f43c9ad5410681b6903aa83c541064c878bc3f5ed940e2a0f45042eea092f0b9fb65062eda4327432082aec9c9616fb053a9d75c3e91d141db2085db4864e167d3c8982aec2ece1f670b7d8299c2e7608bb0afd8769c3fce489adb20c344c2ffe1f7f7320c5a74d28da6418adb87edcbdf986418bb6938f49c0a167ced20c25f418e6090304318298c2eda559af920c59242ce22e450b8e649062edaf440f120c9c9410f9a2418639875cc17ba5de30f9e87ca43eaa4744f620c2b54c91e15b4e620c5db487ed8c4184ce9209be883097d06398344c3e260893064982a4c2de6087704c787ebc15be173f0bff85ff414060b730479ad604177ed38167c08351447020abb059185becfe4e099d312987b3b9f030c010f3a855d416467f2704ce85a743d9e1f7f0ba496264f1860cfb0f9e82cc42e62173b0b338db9410c2089ce9c0c3514843e0b233f93826742d3a1ecf0fbfab6043ceaed81b1f4987535b032381055d832ec1a2a61d4dac0c7934923e1ecf347f833c56802f6810b938229c2e760abb053d857ec3af608e770c09dcfc3e5215751d9e7860618021fc9774085e84e7761e310aba829a42cf9ee819b72878c42e621e450be87da07b102868106a288e04bd620abb05339e67b0d038a81057487ba414fa0ce70f5d82dec1a8a0b30c540c30043e5215fb0efd82fec2e7608bb055d87eec12f61767047d832ec14fa167d62408760414c217a139dd85b343c620945247f7120618020c890fa0834747a49d881842587ed418ea1e750aba82055ae02173b04bd8219c1662173139dd82ba56e021f290efd822ec2cf608fb0b6382224b25617d0db80c5ea4f33dd701860082cec3ef615fb064385e1c3c8e0ac70b338305d4a021f290454b4c043e8236e524ef74c06180217e30bd083184e77608e50abd87a7c11760c670ef19a27c588608ef056aa54049a261e7eca80c79b4aa566adcd280c200411920969057487ba41662157b0ebd822ec15760a4704638319c3fce1587530082c8416120d090fbf87a7c3d3a31bd11cf87f6c11961f4b0b558560452a217c905d887e234c030c010fa0bd00524021f7f054487a74b25608e50477825e4108a574104528587b24030b1d0b84833349a260c010bf185b8c17da44430b10833e42af24183043c7d00683be0c00da00c3004144653ff063a879d42aeac8010fe482ba4ee7e) (ReplayFast.packedGroup 6 0x4a16e398c5d243e921e7105389187cdd6272eef598ca5443d3a16ab046587f6cf229b331931782dbba6630a750b3aab4c4167609bb0b9d856ec2e4e09e7390b828343b99ad31aa2982aed1a631d7b05fdad4c618020b3126a992b93ca630b312f9592b938a6399310b94bd8c3f2631dcd0ae685834b8899931d498825d4d2a5a931c4989fa4cf4a589318aba9a54be26315ff044c83514959591318f0a877643af1a1318b9d87aec16766492ff18c2cec9cd217490fa49abbc2aea461ee718c7ef43aea17bcfb18f68c43fee0b9f0b88a2f8496ae1d751dda9ab4bf4631f110b3b6e8c63e22164eed18c31cd406209950eca857dc2c5e1629057982264cf660d4533e5879d4c3c60abb0f3d875ec16ce08e7257282cc43ca2b8310b9d85c9c3bba0a0d0fde85b34fb966cdf0be86e0c618020b3b0b73a40c43e827217055387e842b760b870bbc640c6167616e72b09680c61802097d56e8856643b320b770fc08200c3bba0a0d0b88a9f443aea167504ba91d44d5a5a7d1b22982aec2ef615870639835142af21e75068a878542cfa17670fb385cec117616a70ed387f9c2f9a7cdb3eb48bed41a1608f112a46b7462e22f5d1044c9832beba308993d296d74618e608e704cb937dc48c1a5d186a58a0043b7a16970b9d833ec10ce1e170fa4827b42ae20d52f8e8c792c1a967192e8e8c32ecd8265576f0e8c20043cfa1e4d0645a7d4419320a990b4c87a6413321f5704bb878bc155e1eaf0ad7825b412fa431d04e7be344171e08151d4b8fe5c6b4e0c750f3a8352c5002cf5134b985f3c2d2e1e9704cb8565c1572173b045d82aec3d76d9510f438311c2fce0947065d9751c108e51830b6190c3bf1a31e894c68b63461a2a394acc68c7b943bca17e50be78773c17aa90d110259048b21a30c73059d832ec2e760abb0fe38265c500239c2cfa8dfc9c12da224965a873d462eda568725edbed44500217cf0ef29d18c1a2a72e305c77ed4697b6280155a882e3c102a72e2d5a8c5854f081cb518400992c43cf9f3518f8882d74b8b9d35184be832ec2df615870f6387b9c5acaf5513abb8582413721ec31248891c41291f55184be832ec2b0e1ee716b29d5dc110609b917407e5461a22b9518b2e97173b2a3097d0ac39751c5d02675ce4a8c288c1646165d48a86c5463ea615d54ef0645461a22de510b36bf945e8221dbeff28e1944188a4412ef28c3004f1ae7a77055d85bec2d0e15870f739751cc4a61f490bbc9d5dd23c18651fa08826fc188a6e5105ad8232c3db658dd065f85db4d4b645b12b8a64946188abc50f128c2f5416ea32730f94877451c21bc51e088b8785f4220b5705278333c2d9e0a4b05918cf04d4ee176d05a7831e41a8a38bb133d99f949cfa6fcb0f6d8276c3bb608cb05658272c1a560c6b0675827ac16b616db049d823ac3b360adb0bd58246dc3220abb05fd8341c184e08e704cbbae44126a0cb33f4c8322c3c7a5de2f5c8fe644189eed91059aa0e443f1e42ef05ea820c416ea8e113db460e4619165de30f1e9bb4c12c65c36f6c8c23250b2215b505ca82dd42faa0bd50f9487e3c115293110be46164619aa5976fcc8e4645d8821f8f5088856d4172a0b75061a9778c3c7a08d33f4c64646166a76f6f0c8c32ec110e15870f6382c9c14ce09670f738345c708efc9153488313d62220b352177b9a463ec6fa60d348c79f412fa1ea53abbaa244166a42ef3b6b855e42f320843044182d0c3bfa09630efa8760c3d260c8b22977f24610020c010b9a85f941966084f624885e6415b21f41059087d8c140a1f910ac0712463cfa4b4f0abc8320c17b21dfd285182b0b512308c95688a1c443e521ffb0add8765d2e2217c94288831cc3f1e42ef28d78322c14e6168b348e85fcc3d66159306aa8213b2e2308c90664a4c443baa42eec388c232412fa08a90bee85f2526221f8f28d782ae43f5215790421aff03262309d50b68856d4150a15f904fc82954594a42590efa9de9b5a2308c904b487cf42e1217d50be4be44417d21dd10fc7a14462baa30e8fc88c3004160e4f6d0add830cc2cae0c9d0b728c844c631b111b2388313dd88242ef5088c78d4e3adc1118591b584302230a310418a384535421f290b5e8c9cd9c2317710f34638463e7a17095550821f3ac23a64104ce9a9dbcc2309690668a6a843c7a64b4fd08f87842cedba11862296373b4230c010b5887d243cedaa118600831cc2d621eb1060787d24747a39a533c3833ec2d3a173b048785a5c842d9c11a33baa683d823089914eb9078b98230cfb41f087bebe823089935d36d04619765576ea08c2c8d188194118adf875b414fda4118bf1834cd2482f4410fb6879fc2cda0bbf059193c8c2d3a1f7f76c098fa419f60afb0f7d85cec11761ebb0afd8789c18ce1d8705f38568d6fc2d8210fbc6df8613da0bed0b5e91864b131a7e18600833ec3df6173b0f5d82cec3b0e0ca70bbcbd00493058be18600825f415ea16f5061f834fc17be7c370aef60f862e761ebb0b738761d9bc19de1849e8262bdbc30a19048c87ca39bc3097d3e2293f043ef1b5e18b55826ac11961ecb0f6d87d6cdca21e12fcf0c25c4c609b9e18600877342b9a1e212cb46a78618020aa72229856ec2c420b870fbc647866a8244daf0f0f078543c30b2353207078618e6f9a10f8a87a54132a15950eca87bdc185e1f5f046f85b7c185216290579b568414960b23068883455b5c3a2e14ad08317c9e46169d0b2f8c9b565c30c27382282aec12e25b24d170c55d4d28e169d0b2faa3843fcae8e1062f85db467825bf71fae85bbcc7ee1571053787d2419f616fb0b9d82aec16761d7b184d7a38667826e2ed470f7e843f9a33c11c5d899ec9cfa67e537e587b6c13b61ddb046582b2c13960d2b063582dac19d609eb05ad85b6c11d61d9b0bd58246d66c209350ef285f94123e16ef04849855c8bf60ab93b6b829bb66c30c017e3085cec16760a7b0f2382b1c2dce0c1730ea82bec2df61efb045d82aec3d76087b0633875ec3b0ee1610b9882cc42f22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1106a2824ec19f60afb0b7d85cec11760abb053d82b1c2d2e087b0ebd8a0053d920af72041ba1833d931ed53b7b7bb2618e60cfb0b7d8c7042e760abb0b9e85a5c8761e6c9868a834455421c6c98600822441322159106ab820dc2f6e0a7704b6bd1c4d28e169d065bb73242aea28010b4b85cec12f60d110b18773261a8aab490bb687cdc6782267b37e599f949cfa1edb04ed8776c11960acb04e5834ac18d60b6b0675827ac16b616db04758766c2f56091b7910834541a2216310ebd82aec2df662530fa4824242ae20bd70aeb87795cd2208f90400879f42f2a1f632825953342b0240a3270a877f356930d3165a4c31cc12f60b7b0b9d87aec2d2e0ce7290b68d279492ba490600825f5ec9216f504fa87c0c1a7e08410f2087ff42c067f27054ea8f041a2a17e306a283445b612fb092a588d104157616fb044385a1c2b0e1de733ae9d7a42e9215a30ffd824243ef215bb043c877643b2e4143164d96d43ec93096d34a382a741802097d068ab87843b320baf1fd06e92612fa0b030b81bd1c41a22f440e524c25f418e6166d5df8a3124160617030f898224c192617fd05019a51c153a0d11068a8351548218c49e7c4ade243cea280105de876f42d2e1e970ecb9a9dc2e7608bb0add85a7419f608670f3387fed3f120c0104be82bd42dea09f50ffea8f042bdaf24152e867e27f3420caf06889d7a39f13097d04818340de611b789f3c4828bc2b3ef308f3c4c300412fabd890acc8766410061e0334a382a742d3a0caf068a835141a22157933ae8761c15761ebb05fd87becebd1bd898600825f5e6120af50b7a827d417ee1e410ffe8580cfe4e0a9d51e085db417be33c1133d8e2eccfca6fcb0f6d8276c11960acb05b582d6c2db608eb068a835141a22db097d84bb2243e0afa890afd877ec17f6173b045d82aec19f60a8733ae85d2412120878fd44c5f8cebd20cfb057d87bec2e7608bb0f5d8321c2cce0c670ec382f9c2b461779043c82424113a171d0b5ead283d913166f047cb022413de15710fa4833ec15f616fb0b9d822ec157615fb0f038599c2d2e0c67712882fb42bda0b1f0b4985af43bca1eb305a982c73811308010464879f42f2a1f63282595334180a15812051877f410a217c9270ab9844163e0abb055c99d73f6131fc775848309bb61317670473bac262e760abb0afd85becebd1f309fa38b878366130d3706a7856fc181e0b2f0aef82efc3f3e0b370f8cbd4233a131de50bf28812c2e3ed3510af77d4261a8abe094484879d45002169704cb8765c2e760abb0add833ec19761ffb271e928db12130d15488482a741a2273e2c884d1f3cd4ede1098ff2877942fca171f4304857bb7c13166d4b0482a75ec120d152e2e944f4f1adf6099400919dca27a0996cb04c34541a2273b71400bf3c30c130c73460487d7411ba0aaf041f833fc2dfedc090b5f82c8d78121f4f0f8c9a51c1a220a9d2934b4d437813099d34a377027a3a20abb047387db411320c7cc604ed1c41496bbf1044cb902328130a9d60f0790263ce608010f3ea0024153216990f4c8266412ee17af069782c8d2012081504ce97fab20130b8f06889e9f4153a7c62c004c79f50fe20b235bf8827f416267d27054e82675c3c216cedbf8f6fc487c61e4f068897174153ae1d0c3f8c76fc13bedbf0ddf8e87841a6ddbf1c8b88203d3de209611c238344416761f3b065d8353c2e7608bb055d82054100e1fc70bb38241c128e0bfb0fc38265dfde20af95af0833e452a255470f378d094dca20b5b066d96d2c11961dcb0f9587b6c2b960c493d8182afcb1ba0cbf0bb687674f225fef1854e957dd022278d6cf78c25f57ee2176d065f82be56bc21f635e78879bc15720bd5497882aec197615870f639751db2a215790f619531cb256173b04928ee1b25e30bfb0fc38351c184e2b653ad97f3c7f2a20d4ede78c584c3db609db0eed8232c159609cb0fa5831ac19d60b9b05ad8766c2f566e51277baa3c5d1e2b95106a77a3c6102a2070d478c200411921e35062a909642f921753054585b444012594304d0831b37ee3a5710f379a64db6e26e5105ad85d6c11960acb0f6d834ed62a21613055f87d8c197e1d9d21fb76dc67cf61e1313e487b6c13b608cb0565831ac19d615ab06ada0dc43d12f950c1b8c353c102a295172b89ff9ce1ce0cbf3d7b823442da20b313e7a822a443ade571854e95fab4ae3097d055c82f54fa620955125182aec2b0e1ec72ea3b65442af21ec30492964ab22e30b236a089a51c153a169d7d08b8784996292513c6b941cc157643f719e0939f471760b4f37e5899eccfca1edb04ed8776c11960acb04e5834ac18d60ceb04f582d6c2db608eb0ecd82b6c2f56091b70c87f1c63f8e0c270b9d82aec167616e70ac3a31c6708e7576fa38c2a74d28db471862ebd043a8e3c95179a8651c7e2620a7ef238c75b58a61a47185b69b48388e30c010ae8877443e82c8b10f94661c62d2e09970ecb85cec157615bb067d832ec3ff64e3d284e681c75162087ee038c3454142a1e1504678327c3fde1e9d37596bec7e76208cf06a2b6ec4dade6a852fab85c9c194e173b0f5d857ec3df64e5aedd8c2cec2e760cfb36b785d248c3e1f48f9d8c79b4df9638bb19e0954ac4cf61edb04ed8576c3bb608cb056587b2c13960c6b0675827ac16b6093b0ad5823ac1ab617db0f1d825ac12366e7706a2b86c4142a1e15064f87fbd636378b320eb87b54c6b9e1b184be9878c15761d7b05fd82cc42e6208d10bc8b6ac4167609bb0b9d856ec3d0e172704f39c85c3ef215cd0ee68350cb889dab1860089e0c16de41d7064fbe2c42dce173b0f4385c9dd96216cd0fc687d04184215793d7b8d2ecedadecb18600857d41a1a1f4104e887e843e521579045485e6466021f6316527e2c6e42e75772b999534b3163167504bab42c35163d3317858722c6147a0b7135927c2c61a8aa0b16858d878c15760bfb32a3682c6c3c60abb0ebda34c5ca6209bb0b9d856ec3d0e172704f3825f4e42e1dcd0ae685de42c1a) (ReplayFast.packedGroup 6 0xce9063682bc43de20b8cf42cc7e54c7b9a859f64c825850532a05904cf8567d4bd2e2990bcf6816610020a4b77cc826043c5ea5e9714c834bbdf331e7d6bcc827f43e7ea5e9714c876fbaf331e7d7dcc85bf4127ea5e9714c826fbf7331711550cbce6557328b990eef6ae674bd20cbf45ccc5db4e095f3998fe6b0e63673308010540abfa3273308010f40a97a4101dc399863cb3664146e09df068882c8c3c9e099d20a5736674bd20d37040783444708e0d4f059d87cec197608150b9d822ec15761fc70bb38241c17f609973c6b879b595326a772afb831144cf66fcb2a9587b6c13b61ddb046582b2c13960b6b04758246d75321f05712885c7c3ec6de190f1a9f02375331e6f20eb85c7cdaeee4090af772a66dca20b5b046587b6d7421d2998f4e96bcc1491e2998fb69078c7e6278d6c14cc24bd4bd25db2de4cdbf2c3cda33c1373b7b2676932092f52f482cbc3eda5236da4cc2005093209810f17a97a5e8220d2ec24ce28655432909904cf82cfc13be0a4b0591b4264133a0c4570e87426753421e4ec84cc292d4bd209bf069b8203c3b7e179f0622ab4643cde9719040a95e9dc2120d4f0511a10632e330c79638cbc8641a9dc719c58c9b94416b608cb0f6db2c64197e1e6d2c6e72c662eda70e6c58cda9dcc01e55f70f09953743bb609cb048daf46598820cbede8cd075cdaee171f4f78857bb5a331f0531f3ba864102a0c790f36ad7843ec629516f0c833543c6a991937ee9b94332336a7737e5957dc3db609db046582b2c16d608eb3e0492cc42e3e59770bcc82ae44b41de1984649bf74dca21e131f3d87b6c2b6a08cb062a85e543b5609eb049d85f24168a15ef2eaeb90242e3dea19f40c8353b5433177552f48577b14331e4d510c7c86767d25c5cd90cc3005f832097cc90cdb94476220a1ad10cc300412faf4117e0cc2bd42dea73dd1bda670663f9ac530f60cc79f5d03216fd0f7e876bc127e17ff06998292d4bd2d47104df610662cdade50fc0cc7e542b6a08250f6a9f603d0330801700c8260419321e2f0fd79af8d4bd20d2ef00cf77a59fd2177504979609cd7c61ddf04ef855b4e025afe9d2f4834db9fd30c0104bea2fa43b320b990f0189db42b0e1d87055d87aec3df61f490b388a20481ba0c3562f462fa7a7d2562759f4c292d92a1d3e98600825f415ea16f50420a97a42bbe73dd2b4b777a612fa0c73058185c0c3e2608930649821dc2e7e17fd0501a90434bd31e4d5d74717a61802097d0ecc82e642c82276d0f438761c2e761ebb0fbd857ec3c8e1efb0ac29894cebd21dd10b447fba616b608cb0f6d8312cdf95eee98f1a915735dd31fb514008792d21a209971c239f51b2dd36a110ee8829f42cfa173d58947eba617ca7082dd74c20043cfa0d33052582c8dc1d20c99054c85a643d3209990fab8335c12ee1d770417830bc3c5e0aaf0f57856bc2f5e1faf044ca93a4171e099d0622ae3a349d31e890622b63a4153ab8e986a2b8743b1d3096d4a04b63443dca1de50bf285f3c3b9e0d4506889f88bc1d39b690689825cc3f6e0c770f478563c10de16df0f9f85bfc3ffe1dff43b485b3c3e327f27054ebb5a4f3a98769840a82674c7d60899353b66da79ad21da305db82a3c3b5e1f5f049f833fc2ffe09ff41b4b5044199d83698f4487c64fe4e0a9d34eabb5a7ec12e1a14e08735a7a8229b295d94a1ca54ad20929559487c3b4ad30c737fd487d7411ba0cdd05f982adc2d6e16af061f823fc15fe1eff0f8c9fc9c153a169d04bf825b550d21fbf06a28311412fa267b19e083454cfca6fcb791087b6c13b61ddb046582b2c13960d110635833ac16b616db0ecd85eac1236a4690ef285f941966089f0bf7824242ae26f3b2c4c833ec3df60a330b9d87aec167616e70ec38220c8e8ec490d234f61a4d79e42ef0f1a82cd4e3add8698fb193bdd51e23050d434c5db43f7a1767047385cec15760b3b0b7d938f4c3aa0a7523997fea7565215ff05ff87adc136e09af06af858fcfe4e1719054e85a742afe17e3063c835141a220d1531f49e30ddb026a85067d82bec2df61efb0b9d822ec15761ebb05dd857ec3c0e1787060382e9c3b0e096d6ad4821149cb2ff2905b7756a61002c0a905b78cf04d326bca90fe6939f45aa21edb0465834ac13d61e9b05cd82d6c2db60bcd6f54831d43b6a4be50f94828252d51dea9e75487ca42ce20a3d251c73aa6100209690fe482825455296a9c354823449e565d9d0fd661aa618021e7d04be858c417d21e510f1e87d042f5a6d450546877f43cc20c8321a368aa619aa17d5064f87794831dbca98bf1821fc79821edb04ed8776c11960acb04e5831ac19d60b9b05ad823ac3b3617ab047682cc42e6208d10bc8857542d0a0bd90abc87d8c2f324ef7547882813815317e313c1bfca611da8f290b188774588e21f29063a92f931e530c010f2882d441aa21f41067c87ca4106a6d82c394c233c3e9eab28dd94c797d5652095ecd94c343c2e1eab29d9848226418e6f1290f8a87a54132a15950eca87f5c186e1ef70afb858bc173e08df0f6f830a42c520af30b27bd1c54a521f856494694a6d28e169d0b2f8344552521e7504b683115b5c1a929868aa24a39253096d70f0624a765c26a82f894c3115cc51b129863982f742fba3384f094c7ed418ea0d4b140085a5c3d2e099722fb85cec11760abb0f438311c2fce0947065d9e11bcc53e3c905ab859dc3d9e1757052782b3c2f1e1e7704a7bd1c4d4ee169d2658825b517920b4f19e0899ec18f20d455014a45c43dca5f17273e9bf2ccfca1edb04ed8776c11960acb04e5834ac18d60ceb04f582d6c12761d9b0bd58246c3daae69121778e11c19760abb3b7b680a618021fb5063a879d4500223d90b4b87a5c132e173b045d82aec3d0e16c7065d87b9c708e734f21a185f943e82084f056c87dc42d4a095325a762f262eda791359e4c3514708e783b21fb78f261802c6c951a485ac43d6209b10b478763c2f020a410414828a5e8e2e6c90bb68583cdf961edb046583454de76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b477c859b43eda9604eb02f35e5acf19605863cb87e41132d3f90fda831d43cea157505a58352c3c96280104de85a5c3d2e09970acb85cec11760abb0f5d87a1c188e17e7047d8251c1a4e1e67050b85c5c19761ee70423b10159b820d4ee202c7a2517f26a772afb85db4708e0cbf28c19bf2c478267e52a9587b6c13b608cb0565831ac16d60ceb0475abfe43ec6a8f174786bfe611921e6f047cb84a4ba8e5ee7067c9743c2f9241830ec290c3c12d215d10f5c822243c660a4d064e62fe614468f39463885c7ba7f3a3f906a78345599b1a3f9e66c87854142a15ef0b8fa3ce4d4ee1e9d0bb6832fc67825d0d37e588f04cfca552b52fcc7b6c13b61ddb046582b2c13961dab0b8d87a6c12760adb048d9075c3daaeee90ada787e63dca089906a2b33641696280104cb8205415760d4f065da74231df3bb7943bc831e4102ab2f9065f822641a8a791359e48e11cabee4bdb353b8a0051e72ccd9050a85c7b65f3089906a2ad3e414468f390b8f8285599b228010b4b8265c2e760abb0f43832ec3dce8c70da7cda9dcabee29d71c239803c717623c114a8957ddeef22801356885a5c3cde173b37e5825ec3db609db0eed82cc411960acb04e58234418d60ceb0ad58356c123641d73d7b7dde799b2cb490f0a82cc42bde9ad94b74879bb0ef30c797dbcf35e56cf1bb79e5bc859d43e32ae7906a76ade62ba69de0e5bce3f641a9e0d15666c834441a8afe311f7295b4b86f30c0104be82bd42dea0b9f061f858fd5af308992f4b735e71cf2a17962bcb61e4cf661f6d505c8292d0af1c5798fafb61e30af3d179040ab85e372f31dcd726c8fa042e4de979844185de4184615ccc4bcc5e542b6a921910bd745e652a21e6d34c9785e63cdae258d0bcc31cc3eba08dd044c87db58172f4790fde7b9e62ceaae7984ba9935d30f18e798b6f85bfdb0f1b679840ab59e7f4f20b9f061f9f55c2e220899590c7e9e714f216df0b7f87dbc2c8a1711593ca3f6314f3e8790b88bf1e364f316751ce0a49e617f60abb513cc32ec3dce721736a37f1e618e694790fae82374bcded4793fa7b02e5e8f317675a3cd0da4e42dd4798fb69b94b28f38fd90b3a825d473820bfb055d87db4c3c5d879844ca3f6330f31d7535697a1e618e61e9504ca856543b2a1f5f061487dcc15e60a6f0b2299ecc11321f6d0525a1ee4123e0c4553dc73ee612fa0b3b04dd85cec2b76172704f39084b4f73a0b90fe6a8ee30f7317e3050ab474415720abb0ebd8351c2c2e1d850ef19743cf88ae4d91f4087a1b4773097d7b5c9f85c3d3a78f70b2f82aec18f61d7b0b9885e44df961e6d0f6d8276c11960acb05b5823ac16361d9b06ad823e543723b4b059d826ec2e7615bb0b938279ce42e4212d0dcc79f43ea25ee70fb1954f49bae08c10aee824b4c226098304067dae6dca296b9270887d6b2d736e510b118248c16b6175b0fad8236c11960acb0f658272c3f561f6b05f58286c14d6081b069d826ac2ed61deb047cb62e5717216ef0f0a9878c15760c7b0ebd8591c102e17313dc185e443ea24dd7046085d6371731ed5761c762e6119208b338eb878d5217250dd05a282b15f0325702c85cc3194b73a0864d05cf14c418bdc0b98b8887db41a8ace310bb38239c2e760abb059dbdf631e7308c9571c85c8cdca21623045982d6c2eb61f5b046d8232c15961ecb04e587cac14360a6b040d826ac3bd629515c9cad4e413e216f11bce85f251a7271d6ce9cc25f41206ad39853fa5045e2618d398f1a87e546eb9b53984009c75c3c6a0c650b32943743e7208a105c46e4e615aa08c93728822cc16b6175b0fad8236c11960acb0f658272c1436081b04d5877ac2b6a179505a2884fc4141ae3984649b94412460b5b0fad8336c11961ecb0ee587cac14360bdb0fed826ac2b962951711c85bc42f921ed50adabb0e42caaa038f11cc200418921f890560856041142a111168ebb0e611926e5105ad85d6c3eb608cb056587b2c3e560a1b0fed8206c135615b50fca9d9442f91e839862ea3f6350736e510bad8236c159609cb040d877ac168a8038d01cc764c11a609b2c01cc77c42da620a0dfecc561c3dce38cb0bbc82b642db242b0c7ecc5c448dedf7d98600bef6412f9d7d98600825f42e223441055d832edf7b31587045387b9c8a2d9bd986008268c3eda171111c082aec1976158704539b17bc7b30c0104be856643b320ad705bb858bc2d5e09af05d7831bc18f299d90511a97a4165e0c5d716c829d42cea5db3250c8e6843af199d9e96cb27643dcae2d8e4ecc292d4bd20b2f796ca2b65c5b21e15050a82f3c3f9e1e6d2a9588f0471769ad937e587b6c13b61ddb046582b2c13960c6b04f5824ec2fb6091b0f6ab6b66f6ee6112cd6ccf3043bb609cb048d898bb15b34ad7766c7cb662f1e0d15716c74b674bd20c5d059778b6779b2157506a58792d4bd254b6de6cc34cc11320d45542c7b367ec621f2ed66cc350c1105ccd98607a536319b3173b0add833ec13767612ca6cc351514b1e4d98b9882cc4ff0257333ef77e3663d12f1590b3682db410fe267b19e09cb9471760b110b8c9bf2ccfcafee90f6d8276c3bb608cb05658272c19d61d9b0bd58246d06b2171506a2a4d6516b21f294dac833ec8df2173b0b4b9544b36b31f490ba48202586b2f9e0c5acc7fec963a15bb0ecb9544b26b31fc904549db9586b398712a8960d66dade0d4566acab5656822f9592c0e6b566ebde0c9ee6acc2324115217c942ac8327cfc2e16d5217787d8cdeed85599dc9be56619f61efb0b9d87aec167616e70ec39c85ceaedf159cb2c834543e2278c306a2a85662e620b314f2c87d242e92461f11416796619f61efb0b9d87aec167616e706539c85cfbdd9659f6f082fec15760cbb2006a62c3f4b32951694c6e9674bd21ebeed2cc31cc2fc6174b0bf98d6143cad8a598699aa163e4b3178f0688bb063a4b30d112c17855e3c4b308c90fb18584c3db61ddb04658272c2d561dab0b8d82e6c1276091b1828878d418aa17c9059e9a0742da2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9650f829bf2c9cfa67e57f74974343db609db0aed8776c11960acb0f658272c1a561dab063582dac13d6171b0f4d824ec11d60adb04b58246c11f285650b4f96d4c3c8e09470b9d822ec12f61f3b2c9861596fc2e1e9d58b26e5962ede3cc10f6d8232c18d60ceb05cdbf993e2cb0b4b4dec6c5963daa615ce8b2e85943dfea5e96042685974bd29e64e0b2ee9643c9aae64ff32e97a5b4cab665573267997810ab3a505df6b9962bfe0bff047faf6943d7db665f33282bfc3dfec084f332fd1051df28a6514a882054e0ceaa64ed32c357c11be1edf71626a9963ec6a8f1103862996159efe31063c83515b90a267b19e0bfe9479821edb04ed8776c11960acb04e5831ac19d60b9b05ad8766c2f561f632e1baa3c500ca09350bf287794183e169f63988ca04edae421f055db49643af617990b9885e446df180658aea885ebff4b176f57d282aede74a75ef0b4f6be963af60bfb13c163e963dcad7a5068a82b3baf4bfb850f0a82854183e169f479c899ec67826eb314a887a74df9667e52e86a97e3e74b0ab91c206ce9618e6bda504f9829dc3b1e0bff41d2c7db41132f440ded2e5315eb4a1f15041b827dc12beee7947ec7d697cb4a0c770ac7a39e43bfde5a5fcd282edc151ec57904ff7e69614960d45062283005be4a089104c8856443b220d2906ab8335c3c6e09b705c083105014a1ee50b3a879d4176a08756e52824c412fa097b0abd875ec16f6173b045d82aec3d7609270b7387c1c148e158704538339ce42e167d0ee685735104a160d0f9685934160a0c234898772963e6eaca5068a85d5b594b093104bd875ec16f6173b055d87aec3c8e16e7060b8229c19ce0a7d390b87854142a15cd0aeb82f5d958a1e6d05c2ad7843dae2951056aa25e3014b09310ebd82aeda389df25c162ad0942e1e1f0f0f578357c147e92c5055d875ec17f6ca255458821fd364a08cf76f0a8563364b081532a3a8c95264a0a2359927cc963cda53dcd992ff495224a0c9ec992ebec4b13e157ed192ca5442d56ce8504d57f497344a157f0f4e93f2c12466e5105ad85d6c3eb608db066d8232c15961ecb04e58772c3e560d1b0acd82f6c3fb6165b04d58316c2b96fa590676b3893224b097d726cae5e4167609bb048685cec2b761e870b938279dd2f1ce258400877c42da6b8b90fc48287413660c1d501c82b043b5a080d04d69d38b344bcfb913c1b85e416ddca258f72859d43c2a0a15068aad3143fde0c9f0467a3094dca20b5b0fad8232c3d960a1b04d5a4f13184bc07157d8855fb684b0c01756287cc42d621eb104d8875dc2fee17810520820a41452e0257b188583b104b097d5ae882aec114e1ee77c98780963f9a08994be287b942fca0815047b879ddb4222465057d822ec10f608c7258c87d432f8ba7c50f36b8f134f8b6e5105ad87d6c11961ecb050d826ade38a0d150f0a828543cee08f7057ba4f1652a2363ef1e2c99ec678238bb6762879dc52a2fee90f0987b6c13b615db0eed8232c15961ecb04e5831ac13d6093b0bed878ec12d6091b78e287854142a08f758d882bdbe38bd1c5055da7b13a38b097d0ac38229c3dce72170ae6877342ef2090d250b67b1618f61d7b665085cc39d8b0d491232833ec15f616fb0b9d822ec15760a7b043d875ec3ea20b31626285f43d58be2c5773c98c5b958b097d063985f8c17160bc30ef164b1619768cc4f162c7bdc185e1d9f604260b1612ae1fd70f5ba7065dcf2493353208288dafb18cc5845387b9dfe09b4c5e0428357d40e194c58b36a13143eda1f0ee262c34559e0984c5869983115318a1f6d04af66317310a1f6d04ff87adc136e170f0f578357c147e0b6d0525821fdee8a1ee5040a85f943bca08cf0ff78327c1a8ae884fba2fb115b90ae144eba2c200411922951704282dbd868a15b50fca85f24167a41990469822cc16667d817d749479c2b024e17056085893868b1e350f6a8327c142ad1d1055c85de415761e8704cb85cec168e0ac70fa2924ac16a6a9453ad087a2c156621db31289479c9c2da945863987fcc132617f304d9830cc3d3a157ef0a2c8f04df96fee90f6d8276c3bb608cb05658272c13d617eb048d83515388a2951102b833543daa0c9f050ab474415760bfb06a38585c3cfa17e306459d6842baa49dd0ac982dbc11521dfd055c87ca416861dd130b767117f1b208cef622c7fbddf0a08cf0b8c824541a8ab7857442ac214193e7217442282dbdd08a1e8750988761bd08b097d0fbc9f1145dc98845856ab4114dca2ad58e822c5d6c11b60acb04e582cac10360d3b0ef58234d56f2571cf7c2c35143c2ab78532a3b45e57709b78585fd85fec15761ebb0f738e32ce42e58f4fdc2c5c8d7931bb85863c835143c2a9685064fb474415760bfb050387e1c1a8e0c276e4299f9447826fcb0f6d8276c3bb608cb05658272c18d60b6b0675823ac1236b98505b7857542b6a1f6354786e6163e0a0bd5047ca26142b6a5ee724ee6261611920c7305ca82dd41916da59048582be4bdce0cf90be49755c12d21fd1670887ca39d0b08cb0f6587b6c3eb66e5137e565a17850a1e357e428232c2d560c6b04f582d6c12766e511c5d9bf2c13b61ddb05658272c2fb6091b20ebb6b63850b9c850465bf2163db66fcb6e42d4f74dca19c858b5582dac16b66e5137e58276c3bb60acb04e5823ac123641d70ada823e42daa5ee71ae0662163eda1dfef442f4745f2b20abb05fdbb7846269b0858b73a336413cd9085f12c82dbbc10b15d5742c856d3810bb70550bc85afbfe0b72177bec8773414ea6f5705869c2339e0b1f49067dad1e59821b7058639b3814132a1d950b1482bcc3f3eab050b36879b418be171162986ac1618f20a4b6482829bc2c8afb790b27ae8c43e320d155482bb4143eda87b93af78247bda0b097d051187db54fc262530fa4aa7843b9ab9e1059d826ec2e7615bb0f438279c3ef27c45566c6a417c8e20c5ee482c7c159af2164f5d1887c641a2a1f6d06a29878c15761e7b0ebd85cc416629e593fff85d239c0b) (ReplayFast.packedGroup 6 0xd337bea82e3bda6b08010440858dc3d6e1db70699a97a5efaab399529ae379416adc535fc9a82fdd2269f935f49ab84d5226a0c5d0b877a4d7226a1ef70b878323c131ea5e979f2b84d3226b0d33609a784d61a669399609ac20043cfaac350bba87dd419ea17f70ecf820fc147e1e3f0b9f82265d86a1e4d4d1a859b487c61e4f7b048345488259a35ce1a82a74133a45750f27bbb2453aef609271e9875596920a750b98825b487ee1791255c670d612da5ed4f61afa0e413bdac35d2f4b80d5306a168f0aff856fd886a17117b4a82b3b886b1f6d4a38879b4678238bb6fea660d7106a0c0f0f5f85afd7fa98835d81a87c3d2069b035c81a824a576299035fbeaa7f53c06b1ff70b1f834fc2bbef7d5784a6ff57efaab308efeac8f05b9c99fd58b88a9255152a08cee7eac7bfd692a16befbeac7a24102a9bd5055b82abc187e08ff067f87bfd77ab16bf062eb021337ab1e7d42ea87bf42b6e1f5f049f85ffc3afa08fd04ff826fdfbaa172362ea7f756754a55f534fb87b6c2bb608cb0f6587d2c1156c5d53b7187a743eda82d50ebf7175618bad604c2eae67543c5e1eaf6ceaeec541a5d99d5e16a82ffc3d6e0d5f0b1f87afc18f292d5372882d6c3eb60cdb046587b2c3b961f2b04d58572c52a2bad504b0ace94153a0d457d6a87854142a1fef5c5c8327bf5abad956d2a6eb5735aae2d57d7466b563fde1e1506a285c45674ab78556ca82a75ff2992d5ef8ab8b56153a1711573270b5618f2bcd4c16ac5e75d822b3a4de6afd3543fae1637043b834dc1132e838c66ac7b84da19f4d584be831cdb1aa0b0304f982efc11321f6d0b88bb655e881d8d5844ca195597cab705054eb7c5500aa0a23479c82d6c2eb61f5b046d8336c11960acb0f658272c3b961f2b05f58286c3fb60aeb04d5877ac2b9629515daa83515f2aa9b54ddaac285418ba171ecdaaf19542e3e15ef732abf1c412c2262f0f379751c15720bd5055d85de4132e1e87140085cec16ea0b47056382e543e8a492b31289020c16a60cf104d987f143f11f9558f0ab19542e3ee65504b0a39543cdee155055d832ec2b0e1ee73abb785563af609971400a00242cda0b310b988d2b42e761e6d2f95832fb1cab5d47055cabba4dfce0bd5587279957a5321d9d055f719562e22da54c32ac2e7c3f3e0c5d6d327695710aac8556f8aa01541446092305ad85d6c3eb608db066d8232c15961ecb04e58772c3e560beb050d87f6c2f360d3b04d5877ac2b9629515a3887fbd71720c9f68e882aed6662a471043f879b5ae89c855af28828fb10ab0cc55bc2bfe5452a209ab0f6587d6d7f2a8055b728b7c53ff2bdf955fcaed1c4147ddf95ef8a8288cdca2175b056582badb72a0c5d064fb1e5416dea8393de771e5744f20abb5238bcc9410fddb95e8e882aec3af6b47169caa91c410fe1e6d6e4274e5616defd954842821fc16daba15774a7f6562cda1e6d5d0aad4c410fded95862e82ffb5b2b17e97aca8226417fdf595eaca8226411fdd595d9d282a758b2a089906af71657f32a08990b877e657b32a089904af7665611321eb7051f8233c1496de95064f857957d2a1fef6f8abb0e415aa6547493c82dbb7d2bb78532a377a56ca8e24d368e87ba561802097d469882aed7fb1f6958f44baa558d2a1da3067fa225413fdc695c54a828dc3bee099f051f878fd4929ea958b7f87ffd112a1dfec54ac31cd052a0c730b79821dc131e0adf524a82ffb052bf4950af9876dc191e175f0aff82d755a720a4b578a7d257c92ab495855b8343c3cbe8094f24ac25756749a495cc4a82d75e12aa89559d2820fd212998958fa78253db629a895859485d5d112b0b5d59d27c256126e1ff7045fa8253212b1eff404a782563c9ab8e4d04af0de416ba094ec04ac2c3d0dca08fedf8ac2a75d1c9df15840aa3c533e2bcf1570f27bc563e221e76d78ac79b5b5c9cf1586aeb0de31e2b0a4b52f488d445a7aab15638a82efda429c71584bea6c541606bb158b88b6c5618bab3a4cd8ae2f95d62b0c5d5b826ac5617fe0d5f0b1fae9641a8a17115732ab4553a2a15db0f65830ec3b661f533de767456f79eeb31428a6b4562cea654705fdade1415761fef0f7395d04e42e5d4705b761456100279150fed8232c2d560ceb0ff5be965822a0a15064f877c42da674d7378a94ec3822b9615055d8561c3dceb411390b8327c2ef25d470ef885b4c17b26ef705b765857142a0b6f1e60859b5742a8d31790a6e856167609bb0b9d856ec13ce72171a566285748e2f215b7e5821fb642b17b767f274856d28e15df0adf85afc165e0d370622adc15e82a166d0bb6832fc478233c141f27d056153ae41505af9a51c2f3de41586229fc9c101e15df0fcf82cbc137e0d3777f2822641496081506a29c7ac5a7a280104cb82aec1976384729db92f6c478283e5065f7bf9674da0a4b559473f961802094106a0826dc176e0c7775f282a75f7ca1e4d34a37ef9618ba0b36ddf2e97a4166e171172d27af974bd2ece5059b72f962bbe8be5862eb0de3e7cbb3a57d1887db41132ec11353b87a743c1d83e585258e2edabca09290b478303d6bca1e7746f2c2d741622b3a4daf2fe395d1c9d5e58639a7b9553ca15f30ef985edc2b7e0d5d044ca3e941a8af164d4f2ec79416520b3706aebb39363cba1e50f7f85afdc3cb0d5d604268797bdcada656702a79942e220bbeef72c2a7551c99ee5eb7282cdc2b7e0bbf0b5fb0215f1caab28eb72f7395c5cabae5057f87bfd0dcb1f4f05aeb021375cb0c5d6d72f699565ca0acf0f8c82c443eda8fa545326cb979c0ab3a5058887b3bc5cb0b290bdb829dc2eae0b5d0588af693b9cbf8e56c72b3393d9cb0a770b88af69399cbda655272b02141132171147d28351541c9a4e5863987bcc2e2283a4fc72c2a7511c9b8e586aeba393b1cb0b290bdbba3962e22b3a4d472fc394fe4e88e5840ab4393e1cba5e923e76c396157692f0e872c76cc3b3a1f5327286839612fa0c7360b2b459418c616630af9877cd4bd215bf0fb6a2994102a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc016cfa85d042fee158f70faa97a4181eef1559d2767d743ea1dff051f858fdc3ea08cf68faac7d63c9aba58e8faeb99416221ebef0fac7a25d9e9a1f58600b3bd41a821e37063babbd54bd28de5059b6bbd7a5ea1756e77ac300412fa86f50bba82bd42dea0b9f045fa97a55af186f5ce7ab6bd575eb173f757a76bd7d5eaa5e905df7abd6188ac074d57ac235c2c6e0ab70edba73d56731d2f5f67a878dc2fee092f041f828fc3c7e173f0622bb6d339eb1e4d74727b3d61802e3750f72a4dd5a8ea0c014c7a83504165209b70bdb829dd77ca1f6d6c7ae97a4166d98f5863cb43d4187e08ff057fbc3d63dfea17951ba743d61802097d57ba82bd42dea0b9f0b1f834fc117eaa190f26ab5e35eebab7563ba87d7c11be1edf5cdaa97a4108ae8790fcf71dd796ea1da30525a97a53a721e6d0622a3e9356eba5e961ba72dd74bd2e8e504df82efc188abeb4c9bac3115c7b1e3758622bf5d346eba5e90b5f70dd75cca17110f5f7f5d7c7b2f57566ba8768c176e0a8f523a735d7416a0a235aba7d5d615fed074dabac3005caea1741723a795d612fa0c73713a8240c18c616630ef985edc2bfe0a4b52f482054dca215bf479c87d6c2d3e1ecb04d58a5451cea1f6d7c3a85c441a8ac6751f9888e031ceb15750ebaa49d43eda9d390b88b29d58ceb0c01726c875ec15761587045385de5e8023d00e53ac7cec117609472da9b89642edd92758f36a74e3c4eb0d336e3a826dc1496a5e9040aa1753b8eb0c010525a97a4102a17235e6a82cdc1a82ece4ea3ac5d041252e4758b47bc1d348eb093f0bffa96d413fdf8758600825d530f20abb065d8561c114e6c13362f7c1d74bd2e8e50607741d62d6e0b0f047f87bfd80eb8fb5055b8343c155e083f061f833fc2dfea5e95dea63ed61002dbb504c0825dc3c5e17af52f4834bd1bca0b8f704ab02d3b76b1e7d69da827f43e7ef3b552f4876fbe76b1e4d38a8a39e3a76b080176da822041502163752f4834dc1a660a4b7beaa94d3db6b1e7d5cda85bf4111e093f52da8333d4bd28de504df696d74bd209bf605a835750ef1b9b5df5a87bdc3b3e0b9f505aa86d54bd21f9f4f8a8292c2e4608156c6a686d62c9ea5e90fcf82d75b4c9beb5d75a8793527320b23405a6bad6100208c9495a87a0411620cb105fb858041602080f505abaad42cee0b5d7d18ace93d56b0c79795a8232c16b66e50f95ac2f2c3e56bf15466a64ad7f96a17750aefa7c541496e034fe5ae02d4144690b504efadc15a96a0c790525834cc102af4d4ea5ac353c3e326e510525834542eb60acb0575834441a8ac951140082ef42d2e39430b9d8d2b43cdd90b5f58ab2155d1c9a0b5ff9ab7cd3816b0a4b7bea602d614969134ff9ac2ca419aeb214ef9ac292d9e6a1f310687accd39e6bb73504ab875dd2269b7358639b9cd42be6b334f39aeccd4156e0aaf061f823fc3dfea5e90b5fb3f55c3caf7d4e59afdf54119e17117a4a6ccd7da6ac53504bb878bc3d5e15af52f4834bd1bca) (ReplayFast.packedGroup 3 0x1e4d5d8a758377fea860d046b824bc10de9374c306e68343c6e09b7062eb63d3341bf20d0bfb87c3c18baa5e906077c837241a0aff0622b41d3241b820d0b1f834fc117eeaf4c106e8035381a0d13757a877fb381be40d04ff82ffc147eb1f50f5f8797414960c45659a7903775ea840d043bbabd3081bb80d0f6fbabd3701bf00d52f48311580ea0bbf0f67835758169f00d85aea97a4137e0bbf0622a4ad3401b1e3f0affa97a418ba15bedffac25f555eabbf504818340c3b4617b70b47878fc3ffee1f50567a97a42b7e0b110622a2a5377ebf3f50b5b82c3c2d5e083f061fbc3d411fdf3f5dafa82b5c16ee162f0497826bc10dee3d970fa87e14108a178f0ae7822641a2a0d1178e8bc9636beb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x890d04c0832643c5e0aaf0f57856bd4bd2d9d4c486c2325fc1a1f310ee48355c2aee170f06478263dd5e9fe0deb06828bc133e159f0f2f8257c2ebeb60d52f485e7b6c1b) (ReplayFast.packedGroup 0 0x1002))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 96, 110, 113, 121, 123, 127, 145, 155, 169, 193, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 96 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 127 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h96, h110, h113, h121, h123, h127, h145, h155, h169, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

end C5Leaf

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b48 b55 b56 b60 b61 b63 b72 b77 b84 b96 b103 b106
