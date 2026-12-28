import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(55,true,false),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,false),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(25,true,true),(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(25,true,false),(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,false,true),(25,true,true),(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,false,false),(25,true,true),(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3


namespace Packed33Bank.R4

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(57,true,true),(0,false,true),(25,true,true),(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(57,true,false),(0,false,true),(25,true,true),(31,true,true),(55,true,true),(59,true,true),(31,false,true),(7,false,true),(7,true,false),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R3.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (57 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R4

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 2)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059469) (leaf 114908697043081))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628540137479)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128105521160359) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65425170161687))))) (.fork (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 59929625501773)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232238784583) (leaf 52232238784527)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 52232104534031) (leaf 61028197523471))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307415701) (leaf 134704738771093)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65426781003847))) (.fork (leaf 65426781003799) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 122609976631447) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))))) (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345490653))) (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722499121)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151125025727869210456654004) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4211007))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4243821) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319))))) (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12214255635) (leaf 12215017526)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 38656098346)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 5538369) (.fork (leaf 5620389) (leaf 5702319))) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355))))) (.fork (.fork (.fork (leaf 6062811) (.fork (leaf 50471936591) (leaf 6243057))) (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847)))) (.fork (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))) (.fork (leaf 97) (.fork (leaf 130) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 18143619768329)) (.fork (leaf 10537361547) (.fork (leaf 52228882915351) (leaf 88253503491431971867082756)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 30239724216359) (leaf 30239321546759))) (.fork (leaf 130303739076749) (.fork (leaf 92487031319405306755432466) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 93696104730988573316399126))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 54430859288579) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 64327135043605) (leaf 105785658228184424664186910))) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 67627146567755) (.fork (leaf 139104127590573) (leaf 62129856946281)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 67627817787491) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528440393833) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 4276531) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4260191) (leaf 4227437))) (.fork (leaf 4555191) (.fork (leaf 4538839) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 98966247473176) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 98967723868206) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 64) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 26 ||| neg 42 ||| neg 58 ||| neg 60 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 26 ||| neg 42 ||| neg 58 ||| neg 60) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 26 ||| neg 42 ||| neg 58 ||| neg 60)) (b26 : f 26 = true) (b42 : f 42 = true) (b58 : f 58 = true) (b60 : f 60 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [53, 85, 117, 121] := by
    by_contra hno
    have : (neg 26 ||| neg 42 ||| neg 58 ||| neg 60).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 53 : Nat) ||| 2 ^ 85 ||| 2 ^ 117 ||| 2 ^ 121).testBit k = false
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h117 : (2 ^ 117 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h53, h85, h117, h121]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 117/2=58 by decide, show 117%2=1 by decide] at ek; simp [b58] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R4.H1 := by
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b58 : CertH5.Sinz.extAssign p w 58 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (58 : Nat) = CertH5.slot 57 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (57, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 57 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b26 b42 b58 b60


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x73c1b3d059e80cf074f41a7b029e0c9e824f402783c7a0e3dc0c78347a0a3d011e0e1e830f6043c083d001e87f703f7781f706f7417ba03dc1ddd06eec0bb833ba09dd00ee0f6ee0edc06dd0d6e82b700b7439bb066e026e8637411b801bbe1f5c0f5d03ae86d702d7406bb0eae06ae8157432b812bb8057079741cba065c1a5d052ec04b838ba0c5d022e042ef002e0fce83e740f38373a0b9d80e7076741b3a059c199dc1338033a1e9d074e034e86a760a9c029d0e4e832701277e089c009d0f8e83c701c74363b058e018e874741a380a3b864702474023a1e1c0e1d030ec3438143a021d0e0e060ef020e040e800743fd81fda07ed86fb02fb407da1dec0dedc0bd833da09ed00f60f7683bb606ec1aed057680bb073b7c19d809da18ed0476007687db60f6c076d0db682db00db70eb606b6815b432d812da016d879b039b40cda1a6c0a6de026c1c6d0636811b021b400db0fd607d681eb43758175b80eb076b41b5a05ac19ad04d6c03583d5a0ead03560d56fe0aac02ad0e56832b012b4115b00560f9683cb40e58365a0b2dc06583a5a0d2d02960c96824b6012c1e2d0716818b068b7828b008b4385a0c2c042d0416c00583f9a0fcd03e60de6e0bcc03cd0ee6837301734339b04e600e687b341d980d9be1acc0acd0166873303334099b0c660466803343e981e9b81d306d34169a034c1d4d06a6c0a98329a094d00a60f26f07260326869341498049a1c4d831301134109a004c1f8dc1f180f1a1b8d05c601c6876360d8c058d0cc6826300637e1e8c0e8d034686a302a34051b0e460646812341118011b87c303c340e1a1b0c0b0d0186c3a181a1a050d0c860486f00860f06838340c18341a0a0d808307034181a040c080dc00183fea0ff503fa0dfa82fd603f41df506fa817d067d7c13e803ea1ef5077a037a86bd60af402f50e7a833d013d70c7a047a803d43ee81eea077586dd02dd406ea1d740d75e0574197504ba805d079d41ceb033a0d3a829d404e838eb831d011d410ea00741fb507dac0f68376a0bb501da0edaff06da02da866d41368036a1eb583ad01ad4356a0ab402b50e5ae0cb404b5045a802d07cd41e6b039a0d9a82cd406683a6bc1a680a6a1935049a009a878d60e3406350d1a828d008d70e1a061a810d41068006a1fd583f501f5437aa0bd403d5f0eea06ea8175433a813aa01d587b503b540daa1ad40ad5c05a839aa0cd5026a0c6a8235600d41f5507aa81d506d5782d500d543aaa0d5405550caac12a802aa1e55072a032ae1a540a55012a87150315408ab042a002a87e541f280f2bf0dca05ca80e543b281b2a0595866502654032a1e940e95c0d28352a0a95014a0e4a8325604940895004a87c503c5781c506c54162a03141d15068ac0a28322a0915008a0f0ae0e1406150d0a828500854382b060a020a8205400283fcbe0fe407e50df282f900f943bcb06f202f28679413c803cb87b903b940dca1ae40ae50172c39c819ca04e50c720472f00720fb283d940ec836ca0b6580d9075941aca05641965c12c802ca1e6507320332869960a6402650e32831901197f0432003287e941f480f4a1ba582e900e943b4a0da405a5c3348134a01a50f52075281a961aa40aa50152872903297812902294014a1f240f250392c3648164a03250e920692e0524192504928049078941c4b03120d12828940448384be0c2404250412800907f141f8b03e20de282f1407883b8b837101714338a09c401c50f62c1d880d8a1ac505620162f0e620662813143188118a00c587d103d140e8a1b440b45c06883a8a0d4502a20ca28251601441e450722819106917e0a4402450e22831101114108b00220fc283e140f08370b82e100e143b0a0d8405850cc2c1308030a1e8507420342f0d42054280a143908190a04858221002143e0a0f040705c3608160a03050e82068281416190409050082878103817c0c08340a0a0501020e028301604040805000287fe03fe703fc0dfc82fe407f03bf20df9817e067e413f201f81ef9e0ef806f90d7c82be00be439f3067c027c863e411f001f387de03de40ef21b780b7901bcc3af01af205790cbc04bcff805e079e41cf206781a79053cc04f038f20c79023c043c801e70fdc07dc81ee43770177203b9876e036e40b7219b809b9e01b81eb9075c81ae06ae41573015c0e5c832e409701173802e07ce41e7207381b39059cc06703a720d39029c0c9cf824e004e43c720e3806390d1cc147004721c39061c021ce083800390fec83f601f6437b305ec01ec877641bb00bb3c33b013b201d90f6c076c81b661ad80ad9016c873603367026c0c6c8236401b03eb20f5981d606d6416b203581d59f83560156432b2095801590f2cc1cb00cb21a59052c012ce1c580c59022c8216001643f3307cc03cc86e6417300733c3b301b3205990ccc04cc806661e980e99034c86a602a67014c0e4c8326409301132009987c603c640e321b180b19f018c0e8c834640a30323209198046078641c3206181a19c143004321c19060c020c8206600181fe907f481fa06fa782fa00fa43bd20de805e90cf4c13d003d21ee907740374e1ae80ae90174873a033a409d30c740474803a43ed01ed3f81da06da416d203681d6906b4c0ad032d2096900b40f34839a703340d34829a404d038d20c69811a021a400d21fa80fa9e07a81ba905d480ea076a41b5302d40cd4826a403503d5383aa01aa435520aa802a90e54c1950095208a900540f94f83ca01ca436520b2803290e94c1a500a52192904940094e1e280e290314868a028a404530e140614810a410500053c3f901f9207c90de405e480f261dc80dc902e486720272700e40f6483b240d9035920ac980b207324199204c818c9f8232003243e920f4807490da4c169006921d4906a402a4e1948094900a48792039240c930d2405248092438901893c0890109200490fc407c481e261b880b8901c487620362702c40cc48262403103d120e8981a206a24151202881c89f064402448222401103e120f0981c206c24161203081d09c1a100a12190904840084878260e0806090d048282008278702030240812080800090ff8c1fe00fe21bf105f801f8e1df00df102f8867c027c403e30f78077881bc435e015e3fc05e039e20cf102780c78823c600f01f7107b881dc06dc416e380dc075c41ae20570197104b8c02e03ce20e7103380d38f05380138871c418e008e20871801c07ec41f6207b01bb1c176007621db106d802d8866c609b001b10f5883ac01ac7c3560156202b10e580658812c608b000b10f9883cc01cc70d98059880cc43a601a620531864c024c402621e300e31e06301a310518808c070c4186302180418800c43fa01fa381f406f4417a203d01dd106e8c0ba033a209d100e80f68fc1da00da21ad105680168873460cd004d10c688234003470fa807a881d4436a016a203518754035440aa219500951e01501e51072881940694414a301280e288314408a010a3801407e441f2207901b9105c8c07203b220d9102c80cc8f8264006443d220e9006910d48c152005221c9106480248e089000910f8883c401c44362305880188874441a200a23c3220122201110f080708818461a100a11010887040304702080408800443fc01fc207e186f802f8407c21de00de1fc0bc033c209e100f00f7083b8606e01ae1057080b807387067002708638411c001c21f6183d801d8436c20b600361e1d600d6102b086580258402c30f3007308198434c014c380980718418c2046008610030c3f401f4207a10dd005d0f80e8076841b4205a019a104d0c03403d420ea103500d50e0aa002a10e50832801284114300500f9083c840e403643c164006421d210690029086486092001210f108388018870d100510808843840184204218208000843f820fc007c1f86f002f0407821dc00dc102e0c3380138201c10f600760e06c01ac1056080b007304198302600460803043e801e83c0e8036820b4101a00ea0835060540194104a08050079070720032086904148004821c41831001104108200401f81f07c003c086e04170007021d81836001604330209800181c3d001d0206810d40054080a061c800c81024082200020787c003c040e021b000b010180c3a001a0205010c800480e01001e010700818006804140301000e008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2449852985c6c2a161d8b059882c227f130a53053e8546c181615ea9dc4c7ffc3aae158d0f6b48e263d123d899118821225b130ab5148882e8a4b131eab1cc4c302c3f5529898a918b4c263131553049189884674216d29b44c7fcc3fd52689848d85c6c3fe6150b05c58762c5e112c89840087a2417a217d114384a2263fe60b8b1d1848226446223d11784ce8c4161137098fae87ef476130a531584c9e4417453309862987ff412361ff305f54d42652c20a5b062d879043d2215d10eed87f6c2f361e5b0ef387c9c42c132098fcd8882610b61e3a9e04c5e6c10b608470f238ee4270130c5b0f204a02614e220089804c584c18a520098b388584a7fe31ff30b454bfc66f4217da9bf8cb9442b7927f1859082ae277e30a530eec8246c3fe61eca9ef8c216c2b752df18f65877626be3179b0eed497c63ffe156b0fb582fb4149921f18a998307418ea09f49b78c8d8417b526f184c4853e43b2215d10eed82f6c2f36085b045d856ec4ee208c89878c7a8c41e3279105294fdc610e2084897b8c296c18b53771860587aaa4ee30a1d0a944edc63d3a1d5c95b8c294c12361ff305e585ae42e32091b0a8d87fcc18160bcb0fe585d2c2c561eb90ad28589415f20a1905fc4f1c62dee2c7185298ff4412361ff30bf94a1c647a215089838c88c447a23a310e844bec62da609e3053949ec619521f649dd8c74c4576316810fd88212247631efd06294f6c63eba15531b5887a8c3dfa0c23062985b4c12362eb18ff987c6a6d6315530ff58306c3fe6160b0f8d8746c2da609e30629492c611521eb89c58c5a0418e209310424482c6176616d29f98c302c11352f318e8482c244e631d31042487ec4666317310b4048cc63a4a09231698c7ae477a20bca9298c764472631ddb0ae84a4c62b2208c89898c578c14e521318ff587fcc17952e318a91898c26c630cc10b40498c6191a1da29d18c7a2418d208690424488c677a20b8a9e18c7a242aa609c90ae487d943a4a36e10b69480c63a620b089fe8c20043f420a610b4049f462fe63bd18ff98d74257a31ea3049185b4a47a31d8b0a8585c6c14a535d1848d8294a4ba3160b05754e7463eca098b0b0587caa43a316151aa88c5442c320c249368c7fcc2c1608eb0f8d8306c51413cd1846e82df45ea134d18ac58782c2b5538d18f568a346156a30d18ad5883463c160b1b05294bd463efa15b29ba8c336410f208390bec4ad463fe617f30b4048d462a320c249ea8c570c2a320b389aa8c23742bb21603066c4a5462c161d1a98a8c754c183a1eb30ffa4b94647020cd89b28c335419692651846e8e1442b7a1f99066c827642c3208030bec831e270a308dd0eaa824643bea167d0aec4be463c7a37918ff9823aa4f232e110e8d4ee4618ea15f495c8c7cc42a993391840787f8c3a1d3d918f0585b2a5b2329910a8d4d6463fe6091a92c8c246c73231ff30a954a6461816156a98c8c56c4184121918ee1856ca7d231fdb1d708796c183a3a918f9385d7255230ca105444ca4614b62291855d8232279231ea905684b246151217db1248c296c16753891846e8300c10061f729048c228413a13f118ea9822ec3d76179b0aad8541c3a4e08170b0a85d7416ba0c1d1eb04e446196a2911860d8582c135521118f1e8f8462d860ba29708c582c18353611863a877d24c233f8104644e8462f3e1d910f174c84613121d53055d82c1c2e4e17e714b08232416ba0ba90f4e858541366153293f0c22bc3b22163e95f0c26442b22152e91f0c26247ec215d10eed87f6c2f361e5b045d87c9c4ac13ee1852d8bb86160e16149b70c2b0c116526e195b08585275c309890ea98776c3fb6179b0f2d822ec3bce1f270464854cc3d3a0b5c9fb0c7c8477412f618ff987b2c17963b209db0c296c2fb52b618b52854ca66c317730b0a48d8610b61e469eb0c5dcc2a652d61852d82c1a6ac31e9d0a994958611921da905ae4a5862e4e17e710b0c88042eb93e61846e85a9c3dce15bd0b298300c12a532618ed48232244c308dd0af485a5c166e0c4f0fa782fdc39f20be11940833646f430a5b05bd49e8616c23ba18b708790257430a95047a4ce8615d6160b064d4f6862f361d2696d0c749c5c82179b0fb082784664131a18fae8554c2fe632a119104da863eba155305c58bf0465431ff304a18550c72012ca1846e859f43afa09529c50c7494157128a192a088c8261431f711050c7a942f513f2184008d0043d1137218b3a821d24e43085b057d4ec863bb21eb89590c216c164d332185cd8790246431f5d0aa98a4842a86262116a085b4a52431f5d0aa98268c3b4609431b10c2bcc2da526218fae8554c2a862ec09910c7d742aa617f305058242c3fe6160b0a8587fac19361eeb1ce04bf063eba155305c587e2c10961ff30b058542c3fd60aeb0b4d8e7064a8216d305798b5043b462ec18b11878f26d831e890fff8747c10912ac184c4825a416d208c89e60c7a24568215529a60c548c3b4524c18a9d82cec2f360a5b0ef385c9c5e83220105ae4dd0611ba084305c1856f256830cd304244cd063d1215530bc485b4a5a830af3056182e8a4a830cf304918768a52830a890b44833c47c831eb10f204b90611ba1d270b9385e6c14b60b9b065382cec16f615bd0b4482e0c470209d89820c7fcc16d520418f18822227f03179b045d4be063c7a37818b4087bac2a16090a95c0c7fcc12360c5291c0c237414b216030f20896062f8215d89cc0c5b0c2ee92981851485d726303178304ec486062f360a5b05cd82cec4d031e41067882a22550316c30f1e4ca062fce220117804f20616760b7b144085a242f820cd89440c316c16761e41047882a225e0317db055d85c9c760315d104e88cc0613120b5d0bae876a43c5208c89280c5e6c173539018ff58268a52030c450ac182d6242031dc50ec287d925c031d79065c4d8063a4a092304dc4e80610b21e409500c23242aa21e409100c90043aa53c018668876e42a713401940085a02480309f30ef9854ca50030a0b0b0587e2c1091) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17070f2d87f6a49cb1fd90b0c854e251cb16b30a994c39615ea0c209072c330c54d13f65846e87ed456ca167d0ade4ed962b520b5c95b2c23742b6a0a030fda4f5963e5a16de96b2c26243bce08170bcd8556c2a7609bb0f5d8232417220ab10a94829742d11326584c482e6c18b6179b052d854ec3a4e0abb0b448e1142eb93fa58ed8854a25f4b15390b9c89e962efa0bc29dd2c5a442ba12ba58b448924452c123a58ab685a2415120b5d0fe087fc4185a15b498d2c754c11760cbb0bcd8216c2a0e1d2704838585416ba177304d24b2962b8208889a52c770419b124a59ef8854a2714b098905cd8316c2f360a5b0eed82aec2ba2099104644ac9613121d53062d8852414b60a9d055d85f9c52c23739046448496100216611aa24b8963d1215530ba285bcc3ec92a25849285b4a644b158705c385e1c2f360a5b0f2d8329c3bce172704f38ba127f8b08710f12854126f8b0a230f1e49f16193637789de2c253c148608dd0af4877a4129e1ed904b68e7162af60b7b0bbd85e6c14b61e5b0ef385c9c52c209e718224cb163eba16fd04cc4f3162fe60a0b048587fcc2c16150b0ff58326c3dd6377910884dd167b220b5893a2c237412b620450aad87e0c3b061ea70ade4d51610c2168092a2c96243e6939458f1085a02528b08010b40825847c8b17f30ff982c2a6c8b0b8b04244991613120b9b062d85e6c14b6153b055d8a5842d123845851482322508b39910e824c11673720b5c9022c2e6c18b621490bcd8296c15ce17e71cdc8a582470b1f790a7c87f3a5b0b08010538821c42d023f210bf9831a43fe62fc89742c237412da175d05ae8e6e4650b1d830fc1856f2790b1d090584831c452f124858f44823ac15d61ff30b0585a2c3f1639049b82c7bac3c7927058b98826546af12b058b0a8541c2e0e179b0f2d892e43fb615d09c82c212474620c710e844841611f2168e9f02c5b2c5c0b39790e844d81611f2092e9302c2fb42a993a05840082ad4196a280504ca827546f0134058fde827f43c79380584ca85a02500b1f5d055a832d43d2a1ed50f1e4dfe63eba1e830541878f257f3164b0b544cfe618ea17f491fcc23742bd21de9066c4d7e62c3a29f892fccda24171539f98548854a253f31d9d0aae4c7e63aa60b9b062d85e6c14b60c170bf38eaa255f3081d0bce88be62f1a162c9e7cc7ec43a112cf9852d85f9a69f31de70a99493e63ada096d04874a3e66e721528987cc58ec2ff61df106424bde62d2a16809bbcc554c19e636209dbcc7fcc2b352b798f8e85aa266f309d911bcc5e6c2af53d798fd885a025af309311abcc2ad469a20b089cbcc782c2b1529798b3885cc47e41217985cc821e27cf316d50b404b9e616460c789b3cc232416a209d09d3cc590c13b12a798ae88dbc42be922798e988242278f31d9d0eae4b1e62b2215f49a3ccca042b6a3879852d82e1a50f30c610bd08a2a240f315070b8387c1c2f361e5b0aad822ec3fb608a71d804f6e6153a153296dcc323419aa2eb90ed14e6e63aa609530f2982acc12e61532975cc7fac3fe61dab0635821d42a1932b98b058746c18a53cb98b448b2e6492232809a5cc556c3d4d24b984c482e6c117630b98f2082a4411913f398b0a832942a6537398b0e854ca4e73160b04d587cd256730a7d04f5857ac3fe60c0b0f8d8206c57a139398b618af82527309890618828c419121cf91b1cc2cec14b617db0ae84a8e6128a2260991cc54ec2f3617fa9e1cc20044fe21eb89a1cc7d742aa609430aa187a8a6073170d0446821d27fb30a5b05bd85a9c77b127d9852d8236a77b335510ade4af6610021d0905848a02466612dd98b8d8542c3b1525d98ff985aaa73b3391105d14a7662bb2355110ecc310c2b793ed98536879542b6936d998208246a4db31e5b0f934eb66143a3e90956cc2234138532d98ef385f9c2f360a5b0eed8316c2ba228d98f488790261b308010f448b9642f4a33590b088784453112b598bc1856f266b322311d1848d6616ba169d04644b56613121d53045283294119215330f5d8556c102d2e59840087d745f523a598fae8554c493231991ecc8dc642a861d43056e857743d4626190ff58306c3fe6160b04c58742416120931140c4f66610020c010f008ef247ad2162318784c66610021e890fae8554c128637190b088784418021e011de48f5a42c462b70924cc20043eba09150b00874043dba0bdd15544dc66100223d10e8482c24743209311de4898642c4627d10b4085c843a422fc90ff982f2c5be216b8930ccefa451513a19840087a24446208490fd88d7443fe617f3122485a0250331e8905c582f2c11d6084913108549449613be9840087d742aa615010e8088ba4128615430fa987a8c3fd60c1b0ff98582c2c36098b0e8d8742450120c529174c20043eba1e3d11e8823ac19d61d090ff98302c2e421671053887484123617cb0f0d8d80460113d69840087d7460d209151f34820043eba170116544f9a610021f5d145485ba43dd23ba89534c554c14a6091b0a8d87fcc18161f1b04cd822cc2da53069840087d7455522fa98b7487ba4112e3ba991d48294c3a62268891d4c7a2414a6091b0b8d87fcc2a160b8b05e58762c10921d090a92822a419713aa98ad9854ca555308010fae8e2a43e022ca98aeb878f449533bd104754e2a6415228a9840089f442d0120a9840087d743a2a095f0f448554c14a6091b0a8d8746c2e3626890ff98302c2c16150b05c587b2c17961f1b0ab587cac3b161d090e98821242a4a08a90fb2880a42da609231d90480a62aa61f3306264bf262d1620309be4c2004634216809de4c7d7415ba16dd0f6e82774591223d113e887424161234c91ca48294c1236151b0e8d87fcc1816160b0f8d8266c3e563c309a64c20043d1216810b08878444662155305298246c3a361ff30b0587c6c183616d30561895226a9316f90b42495262a461ea29ca4c20043c021fb111c44852617360c5b0bcd8296c3a4e17e717a04a9265d6216d29924c554c2da61613044d8302c3c35) (ReplayFast.packedGroup 6 0xc491f3e8779444021de70bf385e6c14b6153b062d8d5f47afb09e10fb0879026afb2c9d04448b4743c822d650b47485f6493a278c9f3ec84146cf92e7d8ff582e8a6cfb3c7d04c7875e417c2278c993ec5f9c44fb373914b04f1f6597a0be110de8cb741512153b0e9d82cec2f36085b052d82e6c15f617db0b4785f1413220cd10b0a85ee43aa2153918dec58643c8121bd84368753c553a2c9d044482cec14b60b071f1e85852797b38bd04c44b2f62f622d1d05f089cf2717b0b9b062d85e6c14b6150714b08dcf612521614939ecb8f410da17090ea78aa742d1e17c504c885854560a1d07062e89292427b15bb0a944f8f62f8a168e971eccb74747a1f0d184e4e8f6507a0ba50b4785f142c2a1f250ec78541477a2152a941ec26243aa62f4d1c6e8585418520929041285f142d12153b059d85e6c14b6163b047d87bec3bce17270bec854cc42ba155d0eb9894d43fe132dd8a8382c1c2f360a5b05cd82cec763938dd8aa9828943e4a1d8f1aae854143fe61d2b0ff58246c18161da306298226c4161355d8aa9854ac3e361d0518aec778c2da5215d84c48754c12520825132ecf6e42ab93a5d84c482114573a0a890a9d85e6c1176245d8464874a45fa9285d8aa987f8c75aa091b0ff9854ac3e362a250e824ae76131217b1183a823241176179b0a9d8c8b2733b086d0b2e821147d39219d852d82aea7d3b2fd517a6874a473da2d1d1e4e4aa76144a1f251b5a8763a793b2f4d1fb64b2763c6208451e26492765c3a351d1b868c2767e3a3a6d1e8e4fc7613120c4913228b2e4763b0a890b448b47415621e409e8ec21145cd92d1d847889eb26a3b0b2d148e8e9b45b59291d84c4831244c8a2cb917f64b87613121d5314b68312457da0b2d13228bfb42a760b3b0bcd8296c3bce0b0714b0888045dd92fed854485a241562292d0f204afb6629a084517a68d7b46f5a39ec9af6cebb47eda39ed9e1682c1c14b63c4d059d881025ddb09290b0e89b824ddb16a50b0a4ebb63aa6086d1592879041562168915d2854ec4982161d0bcd82a7469f13f6d9e168541c160e179b052d82e6c2c760b7b0f2087fc42d1e256d85cc8e5b62c320cd894b6ce9b47f59316d84c485f6c157636789736cc84414b60b3b19164e9b6131222010ef38205c2f36155b0a9d87aec11921d2917ea82cb444e93fad9a568b6b45fa937ad86788ceb24f5b1d8f067885e14675b1d4f0bd8823c45f692dad846e82cb464220a5b062d82cec170e16a7054485a24525a1e410fe087ab43c9e1fb515b288762695b09890e948232411760cbb055d85e6c10b60a5b0a9d8541c2b0e1d270f1d8316c745a0b2d05448c4b4525b0cf1163a4c4b63c821ead0f968793c3a9e0af111d24e8b6108a2f4d1e164c8b62d121e311e264f0b62aa620f105298768c1236151b0ff98302c2a561f1b0b1585b4c17f20c7305d9827143a0a16150f928763a4b9b1e811e66879b417620889052985ec411e2091b0ec787fcc3c4a152b0a824f336151228810bd8833c43b1e1d4f0f128eb544b22150497a6c82346e9b344d052949d362aa60cd50f9a85aac13561ff30b0587c6c183616d30f118768a629b220110a6c779c2fce08170bcd8296c2ab61ddb062d87aec60993c4d852987fe4689b151b0605858aa709b1ea10650879e2609b098904e8857443aa20b51185c49e36131e2cf50f868ca3444021de70bf385e6c14b61ddb0a9d8316c6e1a3e8d854485a246d1b09d10ae8832842b821e409946cbc342a4a370d1f3a87fcc14563cb90f18821143ff1208d84228771417f12f0d9d868dc362ada0c8d0f274ec363d12155318068c83410920cc919088296c167616890f18898342da635751d0682f2a4c1b1f1b1d06c7fcc145625749906c554c2f16084b06058542c2f96169b1406cd5d42da5300d8aa982d4c5fe93ff58b76822ca5feb1e8904228771417f20a2b0b1587fcc18160b8b0a958586c2a360849052985e4c19923211052d82cec151217b11e7a858942a093cf58f968584a59eb1e890aa98d9d469821feb040d87fcc18160b8b05e587c6c2c5608491aba85b4c178a084505fc4d5d6124638a092bac21142b8a1df894bac76442ba131758fed89b642eb93e7585e5879445c0136758a92879442a460cb910988768a44eb0a890fb88b1d63e5a1d4e9a3ac21b42ada1e6d0b2e8dcd260eb1f710bb88753c5f6b1d8f1d6a87f8c4b22170495dac26243aa609a90f5282a242a760b3b0bcd8296c3bce17270a9987fb42ab936b59d6a87f8c508a091a955ac7d74526a1ff8915ac7bf43c793cb58abe856f2596b0a1904024d2d62da62d411be24e2d618b60b7b0f208276410b22634979ac5e6413b137358479877cc3dca1de50ff28305413e6085d196a4d4d614421e40929ac2e6418f139358fcc856f2526b087d050c4c4d6131217b10f5487c1416321e78931ac7d741306168305ef8577c3c9e159f0b6f85dbc3c7a08450ff1823ac6b221f9297eac20043d121f5d0574827a4126e178f04228294c1236151b0ff98302c1716162b0424822c43ff136d5848d89b443a353ad58bc287f8c18a532d584c48754c572a395513aa854cc3bce179b0eed854ec13a215d10f548b2924eab08dd0ea982d0c1186235584578ee942d220bdb139085ce272ab08dd1a2a82af42d7a1e430eeb8557c2e7e1ddf178a8260c14a20b51164a859ba68ab09890ea9854cc3bce179b0eed820ec2a7609d10f5482ec411112b95846e8754c3d7a09bd0419820dc3dee169f0faf87efc3a7a1f3d045f85f7c13063d15178a8294416a2096f164ac548c19aa0c8d0ebc8b6e43b460c95139c8306a5e2b09d10eed85e6c173617bb0f2082dc42f513d159a8a82aba5a2b0c7505fa4d4563d121f231dd285a443bb60bdb0bed85e6c10b60a5b0bdd823ec15f60b7b04338590c49ca0b510bd485dc42bde17850ff18314c1236151b0ff98302c1716162b042485714116208050ff48576253cb16e31f304c79613123211052d82cec151215a904d482d742c2a08a70aad87c1a59cb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36b11ed8876cc3b460cc304468543c6cd60a5b062d85a9c5b0615bd0eed82f6c18aa179b042d8211c3bce1e4710f84d9ae2fb6316d1d35c56442ba12a6b8fae8554c7f5616d30f8d8326c3fe6160b048d82bac456a0c529fd5c7d742aa60c2305d9878f443e60c5299d5c554c14a6091b0e8d87fcc2c161f1b060d85b4c3c4626309f55c7bb411652eab84ac89cac3cae17b70f078caae6f161dc505298246c2a361d1b0ff98302c2c1622310fe5858ac3e5626ca9395c200464560b010600878042e2e3e2b186c4d4ae2aa60bcb0f8d85b4c12461d250f5c4f8ae14a61d1b058d8582c3c160c1b12454c8ae3eba155316a582d4c3b8a0a53048d8546c3a361ff306058582c17161fcb047587c6c2c561f2b060d88c847e1626cb0a9183234111a1ea30561878f415fa24ca9365c7a2474621f650b128549479970af90424854c42ff124cb846e82fdc121e17f70a87876442ba21ddb0bed85e6c14b60ca719818f52e3c3215bc96a5c548c75161f5d0aa98337414a6091b0e8d87fcc2c161f4b05e587c6c2b360c1b0b698768c3a4a3bf116988ce0c78720c0d0acc8be2e3bc60a729bc5c554c44620a530a918e8c412361d1b0ff98582c3e361f2b0b698749477e21f651698857143ca223889d45c294c2a361d1b06058582c2fd60c1b14614922e5c621f0b04b04a22e16161feb1718825827e1708010f4482f443fa217f89d85c294c689a17f89985c7f6c13a1230b85148c5d42ba12d0b84228fbca6a1708010fae824542a2a16010e808567c108a0a53058d8782c3e1615ab0f30822d278171d1b0b058552c3e5622f29c05c576413b21dc11d004802e567215529ff9c237419b209d90abe8b7cc1126389118a18296c2a2d2df3846e87c8c2b7a1643065385e6c3f4d21f39ac8823aa7de71f5d0aa98250c2a8615df0b798260c61e122f38f448554c3ffe1f450ec482e2414d22e249879c7a242aa608c5057c4bdce3d120b2913d849dce3ffe157505f64adce10021f5d1fb18b2cc122a165705db8257c2c021d010f6e82f7466b22a730b22875ba74e71f2705ae4a9ce2aa632b305298246c2a361d1b058d87fcc1816160b0f0587d2c3e3617eb0f958306c3e16095904cc85894555221010b698248c4a820961122187a8a7d672d8305ed8fa4410b60a1d0ac8884f265671d7905bc8af8c14a52cb38fae8294c1236151b0e8d82c6c2e361ff306058582c3c16150b0bf982e2c3e961ecb0fe5831ac2cd608eb0f8d8566c2c56156b0af585fac3e560c1b0f858762c406615d7047b8577468723a310ebc82de457c52033996989b4c43a60af915e98e48c47a52bd38ebc82de475c523d384008c74c75c63c4d05988dc641242168098e9cf04c5a2521d3840087a2417a217d1048449b4e14ca2fe3057c82fe265a71f5d15898914c19ba15fd0f8c85ff42d3233530f518768c4ea60a6519e149d4e55b2210106028bd3266a708010eb28319462a60c0105fc8581453c61d0898a9c20042d022a530f4489a243a1209311fb84a94e10021d410ba0824243ce20b8d0f264914e3eba1e3d17c9875e416f21d6515f14be4e1002155304ac88a4c74622be3064c8a2a42c4a37190ba08750414fa0909056187764120a16d311988248c4a820c0d053948a4e10021e890aa9858443c221e0104cc88cc42c4a30d90b69884043b8a0a0904024ac4e10021e8905e887f4478992d1384008c44c124217211f0282d62622736130ff98332c50f229009b09c20042fe61f4b0b408766418c23a589e09c20043eba0bfd13e88226418a61681058d831846e892fe3840087a2417a21fd10efc4af8e1002091b0b8d87fcc2a161f4b0ec58e38c133129e3840087a242d0209610b0882444191a150c9d71c20041236171b0ff98542c3e961d8b0f4c8e38e124217210e844c38e1816151b05294fd8e10021e891ab187f4411ee2f4d0b2282adc6186252319a04d58e10021e891f1187c042bae0c010f00856247246212318918948c78c61dc51be14f18e2aa616d30ef18c30c124a0c53048d8546c3a360b1b0b8d87fcc1816160b0f058542c2a56166b04758566c2c561f2b060d87c2c3b161f050f3882e3445460a6506048201245471f5d13918d48c3eca09f905848fc8c2d861fbd12f84fc8e7f120ba30b9a825824e471f5d0f1e8308c66120a7304068768c6a470c6519e14948e77a21f1a9c91c5914172d29239ed0822ea62470b790aac4848e41a216ca9f11cf80c3d1222311d188df0c13f215c50529821241236171b0ff98542c3f961d8b057c8ff0e10e2090897e1cef443f9537c385298546c1816162b19e1c7cc4100923c38ea98779c3c2e2e029ae1cac942d3a21489ce1cbc045ee22d0298e1c7f6c5a0521c3840087a242aa61fb30bd987d942b8a08491e2682cc42d021fb10e84858842d5128c397a187a8a618709250ef18ae046ab92f43956c8768a6e8708010fae827a47c052b438b0e856ca66871e8905c5854ac7f8a08489aa1c754c160e17e71ffe8585262870bfb04038de0a7c8715c504244b90e3bf236438a98821224c8709890a8387c1c2f36155b045d8229c46b1344393088541a48870a8d04e14e10e2aa617331d844c10e18361da29021c59e410f2150305914de0e2df20a8493c1c76cc2a653b838464874a4109133838aa982f2c3e36280c96c1c27442ba21d51146c4e60e3e3629839b448768a63071e89048d89a243fe615311b2249a0e11ba08bb065d82aec2f36085b052d855ec13f61ffb05fd85a9c19b216f90f0c820e4150a15bd0f01831e2660708dd05bd85a9c53b12d0384e88ee944a071d510f204e40e154a0b510b0a8b39413a13e038f988f1325c071f730a994d80e2bc616d29301c302c3d153a039c7e88bf4680626fd0f86873e442f9340384c4855e43af2098f0b478bff448b93ffd8fe2854ca5ffb08bb055d85e6c14b6083b0a9d855ec18b62f4d1cfe8ae74151139fd84368753c5faa285d12e68763c4ada1e40937ec84144f1a296d1cce8e97245fb09891ebe8316c14b60abb122e4e3f61312) (ReplayFast.packedGroup 6 0xb929b7bc554c2d5615ab0ff98782c3e360b1b0b6982ecc172524f785118788c44ed28f784008768c3fd61ff30bf9831ac2d0216210a864adde2d52084899bbc23742d12153b0e9d82cec2f36085b052d82e6c194e1d5b0b0382c1c3c8215bd0b0a88d44184122779adb85b4a78ef1f5d055a8d014196924778f1e8308c2da52877852285e14101d2077848d8746c5f6f1ff30b05823ac3e360c1b1d9b4cede11ba1d530ba18230c14f135b78fae87c6c19361ff30b0587fac15d62110975bc262411ba1f230f4e876a46a8617d910214f2de11ba1d5305318798c199938b7846e856f4616f1d191aa8482de3c7a0c230ed14bcde1076157b12c082ec2766f1da3159bc7d742aa61e231a5a4f4de18fa0a18969bc316c16760a890b4482dc47c81313793eb85b4a426f37410aec4f8de53021688971bc754c3da6161d1e3c4e8de3d5208c8951bc7eb42e26152c911bc26241052230a961bc27442ba23ba504c88a802506f1d5310a68ad845f2d3fd78bcd8776c6d1937d7932b854ca4faf1ec305d14ef5e13123cb90544830a46d1a2dd78ea987f6c75c21e5b04d98ea4263af0b9b045d8a8027daf08dd0eed85f6c2f360a5b05cd8329c16f609d90aec878642c3215bd052c8790261af316d052d8fd5e18b60b7b04ec89d5e2bb2179918de4ad5e2bb22ff10ae848d5e3b5a0cad0e874b55e122a15150f9a4955e5f221fea9cabca9ac3b4529578fae8554c3f4608530b798ac226caf16f31d844995e131217c518b68296c18b62d030eed82f6c2f36085b045d8309c11921d1d1db84be5e72061615158285c1c3aa21e5b198548e5e3a4e2501129d4b65e3c4e299712cbc216c3f3539979d1882422532f16270f1385e6c10b61ddb065d8c1324d2f3281103c8959c14b60c5b05bd826243aa634e7188b854cc2d4a1615168b82c9c3e4e085b0f2d8581c3fb60c250b14857425a2f09890bae82d7412521e9d16734c45e3aa6201711fc894ec2eba09b3138d858742c2a08bb0bcd8336c3bb609d10ae887ee4694a0c50900bc2624183a175d0e9387c9c2f361e5b045d87f6c13a215d105a88a4c24bcf08dd0f9187b9413e6220105f38853410b61de905f4822f413f60967173c4f39e2dc616529673cf69c119134e797b388fe471cf253b168185d743bb63f81138d4bd9e3aa615330b52858542f8a3ae111fc8b40a7acf09350eda4b59e14b60b7b11fc4959e3bce08170bcd8556c3bb61d270f5d8ec026ccf1f5d048d8746c54cf1ff30b05823ac18362c6785d18768c2d8637c49c33c79c43e09286784008771414a61f930ac185a0c3fc60af910468ce9e2ff208c1050c4f69e11760c250bcd8281a4b4f21a70fae4e69e3bc61f9294d3c7d7414a621a78b418320c3c792ea790e9858da6d4f08010f988793416121ff90ba082862794f1e890aa987d947e4e16d3049282c9415f22e429f93c82343f260a05057c49c9e2af623f89d93c554c5d562afb05a9874cc3b8a0a53048d8546c3a36171b0ff98302c2c16150b0bf982e2c165608eb0b15832ac2ad61f2b060d8762c7e162fc70f618223417452fc78f44826244e8e1ff70acb85ebc74622b3b0fb28ff44144a0baf0fe7876442ba21ddb0fed85e6c3cb608bb0ef385c1c440216150be28232475c21d290bd6821242e4a1faf0a98879c4121127478fae82374660e0a230f1e876f415862a690b7689e1c6c8e0b150f8a85e7c74222a789b23c7a24688e17571d18857b43e62084917b982422688f366b052d8316c7f0e15d11a038b60a7f0f09890ea987c8c530d278784c48754c3e461e0f05fb8543c6cd60a5b062d8b60c530f1ddb05ed87f6c2f36085b0f2d822ec108e1de70b038791c14ce17070f93831d4440215330eae85a943d3a161504648ffec2f8a17c305fa4cc1e3eba08dd0aa98768c3d460c8d066182ccc15861e3d057e8dfec780e1e0f05fb8243c2fee3dfb0a874f01e74622407159d4d01e3b221e8e9203c20043e6208050aa682d043f293ffb8ec885644184937fb846e8325c3cae1d570bab87a5c7bf7366b0ec88296c2ba216a70eed82f6c2b7a179b042d83154108e1e471b084abee2aa61d5317e18dd345db62e3b168d8fdec2a6635d10ed98a9227ef71e890aa98ecec111a35d10ff985fcc1716164b0f8d8566c14a616d30a8d8746c2e360c0b0b058542c2ad61f6b0bf587cac18361d8b0f518330c41762ebb064b8795c2b1217170bab89dcc6cd60c1d052d8316c5b061ddb05ed85e6c10b608470f23831d413ea089515c84baee3d121f5d128d8e8c41386087d104d87d942b8a0849064e829cc43861de3057c482ee2c6e21d305328fc2a6e77160b0fc58e8c2767729831eed4acee100226890e848c60c16623d789a9dc216c142d253b8e9387c9c2f361e5b045d87f6c60992e3b84c48779c2fce08170bcd8296c2ab61ddb062d87aec13a215d105a8823242b2221db04468f76c3fe61feb0ed182e8c72722a6a9eedc554c3e360a530b698746c3c46160b18214876e2a9e179f18264bb6e3fee1597045b8f36c3be634da996dc21542fda09f49e6dca56c69b52cdb8e9385d7269b715530ea98294c12361d1b0ff98582c3e360c1b0b69876cc3c4615330ed18779c111a179b0bd78e56e4a621fce94adc554c5f361f270f2d87f6c2ba20a53048d8746c3fe6160b0f8d8306c2da61e230ed1822342f5e1d910fe74fe6e138a1f6497cdc7a242aa60a53048d8746c3fe6160b05c587c6c2b361f2b060d8e8c42da61e23104d8768c3eca0c8d044685714175e17af042483074193a175d053985eb42bc61fae904dc7a242b4a092505928f32a4e3709890ea9858741366390304644f46e104a2b42968dcd86c2aa5351b85a682b8a4a3715530f0782fdc3fee33ab04878886c6c370a53048d87fcc3e36321b8f1185b4a443715530ea98d7443fe61f1b05298ebac2da61d1b0ed98582c18361ea3066185b0c2fee150f0ec8857443bb60bdb0bcd8216c108e1de70f23831d42a660c1d05fa4ebae3eba08dd0aa98754c11d61f1b0f1e85b4c15fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6d0476832fc2aba1727052d82cec15127981067782bc4d9835f410a9f5330611ba77410ef485fa49182798105c75630610921e25108052306de820af12fa082d3ac18315330ef385e6c4e4d5f41842288f7ade830a89191c87a12ee831f5d046e8554c3ffe43810f6b8cdfcf3020aef332082a242a76173b0bcd8796c194e177b3b209160415fa1efd04f1856f43b4616d30ff58206c3fe60c0b0fe5858ac15f27e00bb20c7ffcd48209deb320c7ffc15e21d3f05f191602d483080104c482a242a761d3b0bcd8216c173608bb0efd85fec194e1d5b31c0823248b026001302085a0415623534b020c20043eba08dd057e87bf43bfa60010ade8e23c3e6a1681044a8288449721e41048c83082c70308a51aa450e06b3024580bec0c296c160e17e71f9c536063aa61ed31afc556062ee208f118bf51606108a33debcc0c5e14547d59818fae82bf43dfa1da30ff58206c3fe60c0b0fe5858ac2fc65680bb40c24643c815681857c9d004f5014681ac4082622f50308dd0aa982f8c13c616d30e99938048a026c812c8082a22d903098937809c20411de08f10bb887904b10317c105588ca44660570819cbf833c415761e41052d85f0466056f0184c48754c17360c5b0bcd8296c2a0e1d27055d85f9c2a666d01047782a743ee238450aae5b4061312177106528232418521614a280c23742d1259018a9d85cec2f361e5b065385dec2b7a7e018621857643fd2208ca700c754c2ede16df057882a242a76179b0bfd85a1c2b8e1de70a9982a74194a1d2d04c2856843c6974018a9a8ca7aa8030a5b062d8da328803374104ec5e0063aa60b070b9385f9c2c2a3d610aae5800610021f5d0f7e877f4711e1f350ba0832d257ff1ddb1f6b85e6c194e374096ffc5a246bff397f0544497fe3d6216e29cffc262411921ff10558878ec4b2e1e409b7fcdd043ca526ff84c48ebfe19420b710464820a419a13cff846e854ec3e76179b0aad8329c2bce3ede907fc23741736095b0bcd8556c15ce1ea71f6f4cdfe3eba090b13c78542c3dfa370492bfc5dc47e7d397f84c4833c4617d317f9f9f8790242ff17730ece4f9fe66c2155c973fc26243aa61689054487ac4156208c904d4856a42c2a155d1c3fc26cc3a39287f8fae87c6c19361ff30b0587fac15d622b50ed14aefe2b1a328099dfc7a3452e923bf8f738a77c3b061e529adfc26242d4a16150614823243ee20b5104ce85ea26d7f09890ef385f9c102e179b052d8556c2a760c5b0f5d85a24151230bf8f2087dc47e7f0ab104644bcfe15ce09e70af385e6c3cb6155b05cd8329c2ef61f3b0f20884dc2f821688989fc7a243b8a21010502878942ff208b104244a8fe2fc633de991fc262417360c5b0bcd8296c2a760abb0b4482a242d621f7104644bf7e10021e8905e8820c44ebd2bdf903b8314a67bf379f0aa948f7e17c615e31c4f4b77e2b1a35df852d8bc024bbf1dd505e64e77e19e21e4094efc23742d4e1ee71f6fc56f43ca61e7d0b2949b7e2f360ca69d6fc21543d6215b5116fc26843c813cdf8f118927a59bf1d2d05448937e2b8e38df8bcd854ea51bf08dd109b8dd0411fa095297afc32543e69375f85c2854124ebf3b9f1b2f881dc3eba155305c987bf413c61da30ff58206c3fe60c0b0f8d855ac7f3d365f8fae878f411d60aeb0ff98582c12d61feb048d8326c3b46155305c982ecc7f3f16d30599859326f3f389f05a98aa7a773f1f5d05d187fac3fe608eb0f1e821143eba1553066e8c83c76120b3305298546c1816156b0b264aa7e441e1f5c994fc887c2bae16f31a4f4b27e108a0a529a4fc2114681d249f8f6185b4a713f252312074a27e193616d2984fcd47c3c462b1f0fae8e764196a268f11fb4ac7e19aa338f16fb8a4bc2f0a240e9a8fc20043eba388f13c78768c156a0cb50ff585b543fe616810475856543c79221f968587d742aa616f317678acbc7dde1f1b064d87fcc2c161feb048d82bac3b4621ef0f1e8948c3f7a0ac30bc282e4c1766274d1f7b487be7a9e1f5c9f77cf1bc4f5d2eef840087a243eba084519078d7444fa238430ff98849441e20a5305c587f2c2a561da30a8d82c6c13fa15fd0f7e8302c3c16174b0b15856ac3e6a17410b40828643c42208d040282be411621f050f128212264df1e210ba085a0278df0801056a8288c711e1da30f9a87fac2e821ff3147b876ac6e4127af840087d74495e388f13c78768c3fd6081b060d87fcc1816160b0b35823ac2ad61d1b0f1e87ef43e6a0b930a908f93c2d021d410f26492be2aa63b2f0fae878f411d61ff313974bcbe2aa60b330aa649cbe108a35d09d97c2b0c64352b2f93478a8ba665f1f5d04fe87bf4196a15ab0f0582c6c1725292f8f8d8326c3fe6160b0b5587fac15d63c770ed14a8be3eba3fcf065a85aac2b56388f0ff98782c11d60b1b1ea7878f27f9f08010fae8f73c2baa09fd1c4789e3c700a0ab49ee7c20043eba1e3d047587bac3fe6150b0b558242c5f1d2ecf972782e8c3fd6081b060d87fcc1816160b0ed5823ac2bd609ab0e8d8ce3c419f1f5d16a787cd4192a09950f4a821d43c7a28f71ea7c7bf417252d4f840087d74166a15210b4082d0414fa2b8e9f27c573417192e4f8bf98282c3fe6160b0ff589f141745224f864d87bac566d2c4f8b55826ac711e1ff30b05823ac3e360c1b159b4be3e156a09951f3c49e3e2fe63c8f05054ae3e15aa1e3c99c7c20043eba16f305d18e7645b121feb0ff985fcc11d60ad50f1e8da3e2b2a3e789347c7d7415861fbd055a8dbdc711d3c8f8ff98582c3fd60c9b1b874e23e2d5609ab0ff98582c3e360c1b1b87cdde43b45270f840085b0c152a09a30f9a828342a4208f50aa085a02721f08010aa982b543e6a17410b408588412420b0d0bd987ff2641f36b11cab4883e3c7a2a6b14c1823aa681f207705294903e3eba15530b698d7443fe608eb0f1e8294c4f222d409dfbc788c14e52bf7978089244151123f78f1e8de442d552df78fae8fbdc3c7a0ceb06058786c2c260b929f7bc2b0c6492) (ReplayFast.packedGroup 6 0x1d79063785cbc2d4a09910668854cc2a5217b90b5985ce2ac131f5d0ea987ffc14a6091b0e8d87fcc2c1608eb060d82e8c3b464809066e85b0c713e0c3f0b97876cc10a21533048e854a290131d530fff904444c421d3315b0831babfe31fff0f86978442b7e0bbf0f6b85ddc3a3e165f30b88277c8de26af10446830fc100208dd06588294c12361ff30bf9947c42d0215bd05108ad94e3e30a550f20547c6100208dd062a87ed42afa0cb10b40828843c821791061051bc63ffe1d791826831bad5e31e89046e87ffc14a6091b0a8d8746c3fe60c0b0b0585fcc17161fcb0a95876ac18d608eb0b15855ac3ed617eb0f9582124b2e21dbd0ade8ad94112a43710aa685bb42a520bc1369887d543b8a0a7505f650dc610021fff0f2a821543c820c3f051085b0c2d020c191fc4565c63eba1e3d2cd88771455b23db0b0b8c7ffc151a3a6b061f579c63d1209890fae87ffc3c620ab1051485ac4105243d10adf82efc3dae177704678747c2cbe084505298246c2a361d1b058d87fcc1816160b0f0585fcc17161fcb0a95876ac18d608eb0f8d85d2c2c560cab0ab587dac2fd61f2b060d856ac109269310f869d2c43c7a66b12cd8877147b62277304e1825d42a9959b18f4487d742ff22f73057c878942fc61f650f8285ca43e5217fd0afe8c0e2cd6308010fff875e416f20c6533e8831bc100a09df141b82864151a1d33056089812e9631dbd046e8554c3aa61fff06468277cda621dc50b6985cbc3b6615d10eed82f6c2fb6179b042d8296c194e1de7064382d9c142e0b870ade854cc15c62b6510c887d52da6308010fff82014183216810b9782884714a1e40b498c7ffca4625e3105d18dc245a8216c31302578c610021f5d0fff83194cfa2080504ef831f4183238d10f9a854842d015231840087d743ffe1e3d38188277cd0620b7906328201414320b41056082ad2d0631da317778ccbae06308010a9a99f4482220ba31c21820143d862f2f056087e52cfa31fff0ebc8319418de172f040287fa4660663d1852d9a24287a308010fae96344108a7cd134e894344122a1d153ce8c294c5b221e4cb4e8c7d742aa61fff04318318c2ea60a530a8d8746c1816160b0b15855ac3ed60c1b0bfc879342c9a0c6505f6879d43aea0ba2be68c7d742aa609430aa18294c3a36160b060d976442d4558d1840087d7415d209e9164e54346bb22223704c685634108a6b91262899e4416f20ba506328294cb6a308010f4487d741236151b0e8d82c6c3fe60c0b0b058782c17161fcb047587c6c2b36174b0b158306c2b561e3d051185a8c9ca21fd105008aad29ca31e890aa9989443aae0adf042487b0c2ff216d3057c8204c83c16251840082b543e6a0cb50ba08b2d298a31dbd1a0783194c8a31f5d046e8294c2a361d1b06058582c2c560c1b040287fa410fa16a3168d874cc7fb27800b3c8cbf7cd5c22bdebdc8cb46c3a667800b5c8c7a242aa6174504628ec2ac723329f056f883c47c215d918f86888dadb231e890fae823742fb617273448833442aba1e19052887544163a1e4105cd8256c2f36155b0a9d87a9c151215bd0bd882bf43c7a0ceb05758302c2c161e4b0fc58addaf92308dd0ede85b0cfe221fe934488296c18b60b7b0b538dfc2d12317db0b7d82c1c19a215390bdc85852fe230a7d0402877ac3c161e2abb88c7a242aa66d110ed187fac3fe60b8b0f8d8566c109273e10b6950c463b4646e1152487faada2324f70aa95344613120c290be285a242fb2153b0bcd823ead2230c4315ac524463aa617270bf38d5842ab9411199078cf7afc231ff10544578463aa6153b059d893042f360a5b0bb98779c44f95a1184c482c1c3e0e0a5b0aad82cec114e3e36be08c26241852092915d2530463eaa15b4ba08c2624bfc20a5b3c00828a4103a16890e9d87cec10b6155b05b38579c79cd5fe1859d85d9c3dce16893cb08594acfc3098914ef8f3fc14b6168905149e002e7c30b2520f054f863bce5f6105f350f8613120ae70f738579c2f360a5b0aad82e6c117616270b9387cec2d120a8905149878672fe29f8a0f0c327414e57ee18b4482a2472fe39ff33708328414f166e18f5087fc28dc31da305398ede43fd56ae1846e8754c3ffe1ee304a28a1fcb4c20cbd0b5e858cc3b7e59613cc087bba89c309890544854ec2f3608bb04638571c1192178d3fb0c5a7412595f618bcd8216c3a4e1e2714fc55d86131215070e8382c1c2f36085b052d82e6c11760b67059d87b9c2d120a890b29897fc3c820b7104649e5862d6216e2acb0d19849cc274010eef9160417c6173f057882a245bbe0b3aa730c7b948b020be33b5085cfa8cc3086d2fa085cfab4c345210f7291c84c4c172618b449c6841511626184c48754c66fe50610476833b4fd82798106779160417c6153f057892186151224df04965418611ba1fff2dd0877a42fd20ccf110082f9cf302085b05c787fec15095ba1a5509468444021de70bf38205c2f360a5b0aad854ec18b61ebb0b4482a2472fe71a13cc09160417c608eeb8d0daa84131151a18fff9e60415de45812f50c7ffc17c61d3f3b50c2bc41512153b0bcd877ec2ff63548b550c95fc51014aa18fae916043dfa1dfd05f18768c711e1feb040d8306c3fe60c0b0b05876ac11d615eb0e8d9bc842ada086d0b6f8235c5dde0cb4b790c7ffc3dae1d3f06369a70413bd4721846e8754c3ffe09630bdf9e6042bde5d21043697d04117d5d21a2c082f8c117e0af105448c8e42d094521846e8754c3ffe7fc104b1830cc106e17bf3010916043d1209890fae87bf417fa1da30ff587fcc17160bcb3cc082f8c2bde08bf057882a242a76179b045d85fec2d0a0a25045287c941192096f0664826e43ca20848b010c55b4e80217debfe0d3b043ffe337f38e087b5c3eba1fff22c087bf43bfa0be30ed18e23c3a7e1feb040d8306c18da1ff306058582c13be1dab0475857ac3a3669c1865a8f1bc419d71c18ab6821b4e8025f410b6f5fb063ffe0cbf04369b3029d8309890ea987ffc9982)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3d0b698308c851154b98ea9855ccb17144b98a8388604160d58b98ea9954e41512153b059d85e6c14b60b9b04638571c2fb60b070ba385c9c3c8216150bb9824b43a5a178d0b50830d4ba72081d0aae574e63e460cd104e8856443b19553984c4833c43c820b9b0fcd85e6c10b61ddb0a9d8541c13b616890b0a820a42d4a5a18bb1cc7ab413bd5639846e8754cda327719324c94764ebb277d937ec87b4c12261e530b29879f42b7a57610501858542ee648390f20833c459bd48398fcd8596c647e085b0f2d8771c158e22f8b7ecd2fa4fbb236febbecc2b9c2bce179b0aad82e6c3e762680b5ecc2e6c118e15c70f2085e3419e2152cbeecc23743a26552926ac856f2ebb30ca70b5387a9c2f360a5b0aad854ec1576095b16ff547663ffe1d3f292c92fa4c1b27ad904f38796c2e5a09df0ec1913a2f5b308dd0fff85cb413be1d830f2982c4c16066cd92d8c85cead9b309890b4482a2410525de9065094364ad920b7b052d85f6c19a150d999bc8329ac1b308dd0fff955649ab215bd065382a9c3d4e179b042d8556c2a7608e704ad82a243c8208f104c985cb43ca60a4304ef535662ac665690b295556611ba1fff057385b9c13ce55290bcd8216c3cb63cff107f8329c142e17870544879042b7a3cd104d08558c2b66172d0b3e82ed413bd5259846e8754c3ffe1ed325cc82b9c3dce09e70af385e6c14b61e5b0aad82e6c194e0b070bbd87cec3c821615054487a841342157305b985cb413be5e290ade87e0c13b14b99ae4c823743aa61fff394c85a24151216b10b968277cdd321f830f298254c2ae615130fbe85854bbd20b0704d08296c170e0bb4b74cc23743aa615bd065385e6c2a0e1d670b0a85b8c2ae61652b94cc754c16763cff052d855cc5dc15c998fff8784c3ca61d830b968277ac9330989051492722f1331f5d0aa9854ac3e36159b0f8285b4c2bfa0a72bf8ccf3143eb95f198f208bcfcc0d14f19a23494b22ee330ab10b4487cec2ab615e7358c56c663cb644e8b58cc2ac42d12153b0b9d85e6c3cb60ca70bbd95b22da3362190f4082ac42d12153b0e9d82cec2f36085b052d87b6c3bce15bb0bed82c1c2c2a6a1904c48754c3da616a53c00878a4b433175106685a8663aa615330b0e892e42a5162198ea998da4e8321ed32b348784ce8217419a474947a497d2161d380c5e0662e3a46e0ac0cc79042aba48199ed082e6ae03377e906788b684170644e90aae8796c2a4e1d9cbbf4c7904afd30b9b04ad85e6c2ab6157b057393ea297d31d533314854cc2d621de71c6f85a22bbd31e41190487fc29bd31e890aa982e2c3e36159b042485b4c3c4a089d1dfb5c7a63fe6096aa8f4c754c1512153b059d87cec2f360a5b0aad82e6c118e15c70b138779c2e4e15e70f20854cc2c3a155d0ece8744ca9d216530eb185e32a9d31d130b1a854b289d3165b0bbd8790414b209d8a474c23742b7a73c9065382a9c2d4e1ea70b0e85e6c10b60a5b0aad854ec3a4e1e27055d8256c2d1261e1054458da611ba093d2b349cf242ac6161d32b490f842ca56569aa948b2842b6631f9060b8285c2c2e179b042d8296c11761f670e9d9c9849a521688ab34c26243aa61ed333f0855cc12e61615058387c1c14b6155b059d8229c2d120a290aae5d1a614b6546985bd85a9cfe514469bbd485854b0d31507058385e6c14b60ca72054581a61736095b0bcd8556c2af64fa98f5395b22ef53098924e482ac4145216b104149b6a4194e1ea70bcd8556c3bb6153b04ad916a2db531d533f1487b4cbe5272a92cd4516a63c822a910668566a66e8249a8b4d4c5d6c3b4149a98f2982b9c13ce15e70bcd8796c2ab60b9b0b1d822ec2ef61f3b0f2082a2411e2397f337082762e5530b130e89992a43c820b9b0fcd85e6c10b6153b0f1d9f842c95340a9052d85f6c97920a890b9d87cec3cb6155b2764502a616f67f298f7395b22be5308dd0ade8558cef9255291650856cc63f20c17050b8585c2f36085b052d822ec3ece1d3b1440934a61512397f04c9554a615ce15e70bcd8556c17361f670f9d8790415120cf104788264afc537c293314578a63b061e530f8182b9c2f361da6b314c23743aa6153339e48779c2fce093d0bcd8296c3ace29e4be14c23743aa615733be4824f4bfc20a5b0bed83344bf920a890650879041736179b0eb382b9c79cd5fc98f9d92b242ab615e6bbe4ca77c79fe20ff052d82a243c8217db25e4c328419a173c98ea9854cc3bce0be70bf385e6c10b60a5b0a9d8239c18b6288114ef82a2473be0992a4e4c5a24e393153b0b9d87cec2f361e5b0aad8329c9d93177b0af395b2611ba3741146f8794c13b20b030ade52b263aa615731b7f54b26bce216890a9d874ec1676173b0bcd8216c14b61e5b05cd822ec11f60ca70ef38756c2b760afb064385f6c160e17270bc385854144a0845040087d743ffe5249057485ba43dd209e9044b824dc2f1e08cf05678573c2fba3a02b2a4c23743aa61f230b9c854e42d6627a4b8a4c5ee43fb1514984c887a5ac2931d530b0e854cc2d4a1fd9332487f3aec933667052955926109a178cb324c262411ba1f230b0e878a4af1227a50a9c54926bfe275093024877bc12be175f3c24875e418ca162f04c895222f09370491b2b8330caf12162eb824c54a41322162eb024dd624e71229570661832bcaf1209910a9455e2613121d530b0e878a42a6617390b5287f62e713155336c482b4c11ee740115df8577adb13340f26c4cf02c14a575898ea9875e418ca53093f4494624ad120c2f274487abaa3131d530f3793a24195d7e898ea987cbc14de4e898b528264451f1568984c490224a9121e290aae9e004163a1d3315358ef4485131f5d0aa9823ac3e36159b17d8878f2a9131d530a9485bb42c3a15330ed985a943fb21fcf107285ce281131d530b618294c3a36160b060d85a8c961215290b76858744f062a68a584c26243c527b90a984d0c2457c21528a184c754c2c3a0a1d0a9985a942f5d75098ea987ffc2b7e0bbf0e8f8597cac12) (ReplayFast.packedGroup 6 0x6d653eb295154d8ab74550f5685b7ae8ab0cad1eb2551563e5a1d4f0fcf8787c3e7e70553c4a94152e0ab1d79204a5415613124795051485a242a760b3b0bcd8296c3bce0b07284a51e56131208dd0ea987c8cb92a168d254a982542c2a15070e8382c1c3e0e179b042d8296c2ab6163b045d823ec3df61627057d8299c167608a7393085a241512155d0ff8820a43b3a1d730f698e134a9c94a958ea98779ca7c2179b0a838749c7cfd5c95ad0885d742c2a1d27051285e6c3bce7714bc4ac7c34b42216152f08888dc2d1150958b0a98256144a7714a04ac7ebc3a5e158d141b8991471cd771584c4913942d120a890558828a42d62082931b294d94bdca5de9051082684f22a1f2d046b5d4562aa6771106098284c44ed79158ea992f942d4a15330e9987cb4bc2961158bda856d412fa1f54af0ac7d7411ba08ef0bc294de419ba1dbd2ff287f7c2d1a264514b08fc442eba0a5b0e9382c9c12760b870b5385d9c2f36085b0bda856f415c608fb0f7d8285c100621910bec9fb82bfcb08010eca85b0cfe320ba30b408206c18320c0b0af5829f297cb1f2d047787ebc2f0a37c93cf29eb943fbe1d3305ca94de42d860c1910055e79611ba168d14b08296c170e16a70bda856d412fa2b58af72c754c51020ca5052d854cc124e172726c05eb9611ba1d530f91854cc2ee6155d0e9382c9c2f36085b047d82bec14ce54e58fec8be9486c944e584c48754c2a761d3b059d978442f36085b052d85a3411f61627057d8299c2e4e4d810a999e0042d4a1e290fec9952486c953658f9682cfac6cb1f2d04bb50d963e5a1d2ebeb2c7ffc3e5a1d3eb6b2c7ffcebb27d8526e2833c415e260a50b0a82894af4a15bf05df87b5c2eee08cf0e8f8597c15de666527929d8e2cccb08dd0fff82ac42d121d3b059d85cec10b60a5b0f2d8756c2fb61787203295a943e1a088d30b8830fc13be0a550bc88ad943f6a3cb50610501963ffe1d79063785cbc17221619344855e963aa67ea5055885a243a760b3b042d8296c2b761ec70b939c694cb4a161d040e854cc2ae67b24b2d2c54a42aba0bc10516820b4119a7b24b8d2c754ca04a6dc50ab9854cafd4b1d532a5c9a8142a66161d3d8255a96156216890a9d82cec2f360a5b05cd87b6c117617db34a28754c3ffe16a50a99874ccec7215530fff8c1343d1a0c3f3b888778c2fc62276b052c2c1c89720a5b055882cec2d114f258ea9952e4e10a15332ac29a812f64b3aed0b46958943aa61f230a999a8142c3a0ab10b44874ec1676173b042d8296c3cb615bb053382d9c142e17270bc3854a42aba0b910616929e43f860ae30ad9558963aa61ed30b52952e4156216890a9d82cec2e76179b052d8796c3cf608c70ae39e0042ef62af9041a826d43cb209d8b412c554c2da631891cc154096f78a16a52a5c82ac42d12153b059d85e6c14b61edb0bed9a512f78b1d530fff854ccd40a0ab10b44874ec10b615bb3b1c9b7162c3a39f8a6e2c754c1512153b0e9d82cec2e76179b042d8296c3cb608c70ae38589c3ece15bb0f638285c160e17270bbd85e1c2c2a0a252ea2978443e1a78c53662854ccd40a161d2fa25b3163aa61ed30bb99e004125a081d0bc65e3163aa61ee30ab9854cc3a66161d0aae82c74de8a5f4585588e7e2de8b6f05046e92ee4ad726bb9230282374127a1e930f929f5143af2152321888554afa8b1ead05d7575163ffe15bf05df87b5c2eee08cf0e8f8597c928a7638b4a2c2a44b4314945be2298514a9726a04b0a2c754c15624e450e9685dcc2b394e45846e8754c106a15bd352285dccac92092cb522c754c2a66159d049685e343c3a71f8be22c754c3ffe1ee30ab9854cc3a66558505589ae142f1a67850a9482474187e5785041a87a4c111a77110f92875e418dd57858ace878b2cf0b1dc11aa883364110a1e92b5c2c23743c3a71f90f2a856f4106a4904bec2c779c6d7e179b06789d6162a760a88aac2c2374f90a0a890a9d874ec2f36085b05cd85d6c3c0e08c70ae38589c3d8e1e41061a856743c5a178d0b5887874e3f215bd054982c0c134a1d510ed05f21619e20af10f2082e6c3f36179b042d855ec120e08e704d29cde43d257085860b8285c2f36085b05cd874ec4d016f058b0e9c414f60a0a890e9d8d4ecd6097b058678828b4b0316b05846e854ec3a76173b2f0885e6c10b61e5b0b4682e6c190e17870f20830d494f215bd0faa9241618060bb4b882c23742d6216890e9d85cec10b61e5b0f638285c2ef671f92302c56f418060b0304ec5a8163aa66ef90544854ec3a760b3b0b9d85e6c10b60a5b0f2d82e6c11f61efb0efd8781c3cce1de70add829ec3d8e0a170bed85dec3c8215330fff9fbe4ec72161d29fc854a42d626bd90b5083342a7f309890f91820a4132217d924fc9af642c6a16a10ad082c8c14f209a50b7c9bd0293f338b738fccf3442ec616ccb0fcc288c15aa090cbf7cc30d4109a6bd8b77cc262411ba1d530fff833c415e21e411b5f82e6c3f360c5b191f854cc2f36085b052d874cc3bb6153b063d855ec110e15870e938319c3ace0c17048385a24134a1e310514820a4a2f21ead04ef9cde42b7a0c430aec85df411fa15b2b9bcc7e64630153798aa99a5e42f26091b0e8d87fcc2c161f1b315c8306c2da608730ed1565e6106a15bcb4bcc554c3bc6287f0b69545e62aba2961058e830b43e1a44790b469f1e2ecf31f5d0aa987e8c2f2546798f448554c2e8a08c50bfc529e611ba3cd105da879f42cfa3d1abe3cd31e479a20c4305da531e611ba15bd0faa85e0c17694479ab5c92ee4d77270790f568567ae0f35bb939dc8759418ca1e650f56831dc3aae092f36c88263415be1d953e4856ee63d5a1e4eb5dcc7ab417bd4bb98f568207ae77308dd375c856f415c63d1b066182e8c3fd6081b0ff98302cc57215eb24dc88644616d49b98f9187f0cd1221fe90f56829f43b2a0adeb75cc76f4cd721fb9066855ae63d5a15deb35cc2374c5721ff30ff582e8c19863d1b047e83362c5731f5d0aa9823ac3e36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b650bc185ed4146a17030f20820843db14a6d8ab2901b2e4db1e0904b285422c4db0a453c36509b6131275ad0ea9571b611920b710f20531b614b617711148551b6146a1e40b236c58dc10322b72bc36cdc244d1e2d88b436c56a41191486d841a830d42b7a09550f20501b62eca37790f8d8ffc45d4d4fad8470857843c8157ad852d99eb62d4e1ee737565eeb62b7a5bad84c48754c194e16a70bcd8296c3a4e0abb0bf38a58416ba75ad850e830746ac208c8a2d6c83c44a9179ad8aa982b4c2bae08f71a1c897e4746161ad93a2906b62ec21ee10f2057ab640623c84b756c2374d55a23bf04a985ed43f6a1d030fbe856f2d55b3285046e52ab63e620908b956c20042f420c610b4050ab62b7a15630a99572b63d12081f063b8755c109154ad8f98879c43fc61f9316ec82422d15b1f2d0ad68743ae15b08d705cb982b63fc61f92a056c237418b208593796dda042b794f2db19a9e4b43e1a3211052d8316c167616890544974b413123bd70b0a8c79468855d2d84c4826a411923fd7045d554b610f217d90b1c83342f25b16f304269b732d25b09890ea99d764fb0a323f14a0854ec1676179b052d822ec2f7615c70f0b85c9c642208c90fb885a74576a155d0bd487fb42a66442d0aa887d443c821eb12416510b611ba1f130fb98240c3a59482d846e856f416aa3376b016c2e8c3b461ec3368857f362aa61feb040d87fcc18161f1b04cd92f542da55bcd8400997d43eb94bcd8bd985b4ae79b1d4b045588bcac79b73d50b0a50f362da61ec3153457736f66a0800b6e6c20043eba1553295a9f334147a163d0fd18218c3fae0bdf35dc82e4c1236151b058d87fcc18161e0b0bf9855ac2b5671f50f1f832543c9a1f35055a85484859b1d410b405f33610021f5d04229433415d216e90f74827a4112e178f056785f74b7723a02a866df7d43af20b790eb282e9418ca63f529a685c7c103e4bb938fa8287c14a6770d23468787aa69b758d0aef8755c175e092f38fa82b7c8a9a6c553ec2916328a9b08010f448294c1236151b0e8d87fcc1816160b0bf982e2c2c961fcb0b3582dac1496174b0b15855ac1836478d2626832c41162168104248594412e22b78a626c7a243eba08050bfc82be43fc66f8d042496d443e3a1571043e85f342d521e0d0b515be3613da1fc90aa6822443b2a0a18a3c6c5b7c171a4b8d0bcd90ed2971b1f5d041d854ec2d121e3105d8820143c9a09411e9b5d636e11a1ecd0f5691a328b1b43b50bcd8776c1076153b0abd873ec104e1d270b44910d417621fc50ae085f04cd1b3c01066c51a3614a6091b0a8d87fcc1816166b0ba5858ac2ad60b8d21da85e6c1076153b0b44878c417621e4d0402825043d2a0a18b846db154811a71f52286502363eba155304a18550c9e1b20f10b515dc3619aa08010fae8246c16361ff30f05823ac3e1615ab0f9a832d42d2a0a950f30878f412420be305118cc228a1b1e8904c49a83414a61e3104588246c163616890ff98782c2a760b8b047587c2c2b56179b2dfa822ec77056a0d85298246c2a360b1b0ff98302c3c1617f30fe5854ac2cd608eb0b15855ac3e1615ab040285fe415f25bf537fa87f7c171a0c950f265bfd6100228050ff182d042d0247f58f10824843e095bf58400830043c0208d70f308a012c7eb159f0f568d42afbeb08010fae9f6d4f5ea6c5534fa997d6122a15150acf8c3443e6969f5b8fa97bd293eb23df15ef5c7d6131a321115fb8f2e47d225400af7acca7c2bbe0adf107898e4417461ec320885ebd611ba1d533aec9f614daea321113218d70c14b60b3b05bd85a2415120af106788e5fc3c8208bb0ae085f042f361cfb0e9385d7416ba0a9d0a99874cc136616b30b0a87ce43e5e0a250f4b858bcbaea176f172894de4faeb1dbd0ade575d63d5a221eb6bac200413121f5d21da85e6c2a76157b0b238209c3a4e16890544878c43ee20af106788232419760abb0b5d8216c14b61e5b0f438771c18b60cc70523879042f1a15c10fe085f04f0ea09150e8a8567c3d5a79d0bc3ad4ed4ad721ead046e85dbc40ee17930f718778c2fc65bb51728856f43c6a79d519fc85e742c595bb58aa9910d415be1d33113b54ed6e80215df1a0750ed69b6a0988bedac77bc2e3e4bb932da536d6117617bb24da82322cb6b59b51e5c878c4d72159b584c69d924143d49b5846e87dc42d3a0a892270854ec2f36168704638571c3ece178d0f168740c956a16a10f1a52ad62f5230a129ea54ad610021e890440832042f1208f70b7b831dc3d5a78b50f328d27af16b340f06328294c689a3f0ab85ac26242b1a2bbf1e5c8afdc14b60c5b059d8da3477ae1ddb18f289842f66b33a705fc56cd611ba0b7b0b538cc0ce6f23d4ab19ac563464220a5b062d828ec12760b3b04c382e1c2d120a89309a9e8d2d26b1da31b4490a22e26b08ef289ac7cb441e1613584c487ac45a6e1e41046482684117615b50bcd85d3459b57a35b91a82ec2b46b08dd0f2082684c22972358f4087f0456ca15b5049a87dc415e2397f149188e92a86b16d3321ac778c2f2544358ea9874744cb95835859f8d0e42dde5365060d87f8c657140359a1c94d9441e15fd5840087d742a2a1d150fcf875bc3e5a1fe31d6a8db6417994bd58f61822cae7ab217f0ea954f56114a1e92b1eac2a945d6e16150aae9b75670fe1d52a6ead13a42b7975d584c483124199216f3276a5e75611ba167d0bbe8576293ab16890e9d82cec10b60a5b0add85c9c42ba1528a76ac26243aa61fff292a82394185209290be2820949a2216890a9d82cec2f360a5b0f7d8779c2e4e1533346a85cbc2b1a7c10ac6ac7a342ba168d58fff9435442ba172ea86ac7ffc2e5e1e890ea99f0442aba1f0d0eb99b154d2aa1d7905d287994185e1d2f0f4b85cdc3f9e2231063c82e6410920a53058c820bc2ae2091b0ff18e6443e096955840087a242c5e4e55058085c043f121fd7194f8755a9cab0c2f04c6832bc2d1e7255110f8577c15be3667164f5c95611ee349ea92ad3c64ac72) (ReplayFast.packedGroup 6 0xb51055283344e0860a5b05bd85a9cf1067a82b821c21ec29f615fb05838559c2fce58830b0a82e6c12b61e390bcd8556c2af61ea7109b52e0e3fe616ab278154e0e13122bff2941823242f8a0991066887544f5060a5b0edd853ec2df60b070b3385f9cfa3a68910b0a82e6cafd2161930a485e6c2cda1d6d041d8fe92f5070c5b05bd85a9c3c821619109b54a0e11ba08bb055d85e6c14b6157b0b538dd04426e09d90f0c8e4d2f1073741179a5620ef67a0988b441c26243aa64d3d0f6985a942c2a17c536ea9bc0e922208c8a781c325415697703840087a243ffe0b010b8087c0418220a110b08824443f121d17064b8215c3cae0ad70f6b8775c106e0c010f009d7742af21d7905bc8759416ca1e650acb87a5c11d273fd0ff089e8417c216e10eab82e6c18b617170bcd8296c3bb609bb04438591c3a4e0abb062385f9c4402480304c685d5c3b5a6bbca401d800c2eae09ad35de5800e13121d910f6882d4418ea08c90be2828742a52175d05fa857d42b861d4d0baa5cff6b97a6b7d0ff28339413ca09450b8b987f43e6215ad052982c6c2e361e0b0a8587c2c3b1651fd84b082c22c3fb08dd0ea9876b456e61fe93dbe88534d77a17571b358764414b615d1062d82dec2d4e1ddb05ed85e6c10b608bb0f7d8211c3c2e0afb0f9c8770c2b8615330ade87e643a4616d90f3c8e24416a21d512136831d44de21e410fe08a9e2f6fb098d35de85d5ad6fb657d28be88804429a098d0b2e85d5cd77a0cad0ed68235cfb0a1716b2bec755c77125b35052d85f6c62da51490ae8545f62a6a567d04c685d5cd77a0b2d0ed698b742e2d567d90a687ab411ba6bbd0bab8d9ac3b220a5b0ae882dec2d4e1ddb05ed8fb5c2f36085b045d8211c3c2e1e47063a9fef43b8615c3141b856f412723550bfdec23743aa60bf50efa8307484da097d0a99856f42d4a3890b5dec7d742aa646bd045185b0c3d864ebd0ff98246c18a651bd0f1e833ac15d60c0b0b05829ac19364bcd0e86546f62aa60ad504f1854342da63f31053553af63eba0c6b04758ae3c2a1946bd8fae9d0f4144635d10ff9823ac3c7a0a5315d08e6242a355cbd85f98551457fe78bd16818274416a238a4bc5ec26247712098d0bab954f4165a57e93476961a4a8d20a5b043d853ec2bf615670bf39ecf69a7a16a50b0a85f1411920b51175b9efb42f521e410f50954b29a7b0989331e8754aaa7b09890ea9950f4e87a08230511988f419aa08d70fd695fa4d1da5469052d85f9c2a2e4a3d331ec54cc6a861fc505529f47411914a3d854e85a9412261f72b11ec7d74987a1e3d15d082a544a894c3db6ee823aae87b609d0b51550f6114616c30f61900f43f5a08d7064a833542a1a4b9d0f9a500f63eba15532a348296c87ba1e3d067582bac1816160b05358326c3a1a16d3058e876ccd7d943dda12e82b5418d66ddd8ff985aac5ebd75dd8474925742de66edd05969d0043aae156d0bd685c5c11ae0a4524fa5fb76148a340eaf6ecaffc52e96eddb06e854d4f5ba09450b8b876b4cab97adda86e85c5c39f21593216e88804c5bb75d53c9650b763bce17e7040b9f6142f360a5b0aad8235c2a761ebb0656881dce4c23ad505cb543763b5a329eb06edfd743aad40ddb9ae82372febb08dd21ae87f94182a22010ef385f9c2f360a5b0ac38cc0c7712735db0b68310c29fa1fb4a1aec73e47712455d32ae9b17410120a451d93595762b0a340ea2aeda574128a15ad0b8b5a5762b5a6c5ca4aec2e842de6665d2f2e876b417c21716af2ec2f842e2e0a453b2ed89b48cba33deb32ec7f843aad465d8fae8ccbc711e1da3065a8306c3bfa32b8b12ec55b42e2d425d9dc49f17614460ad50a865b176e8ba1716a62ed9db42d11745dbaea98cd2a8bb1ff30f8d8dde288bb0a5b062d99e72b0bb61ad191295eb45e01705d8bf38853414b61ee10bb08e022bf3b16910f205be762eba4f9da13682d72ef3b179b0b23877d2cf3b1d61057087902f73b0801056087d043ee94b9d92ec831aae73b411d046454e763ca6639db6ce8254a873b1e533cce8254abb3b16b12e365b67611ba1d5304898744c8559659d862d8f5f4a8d1799d846e8754c16c61d630ade8784c2a65619d9ae189e82833b204513d091a72bd3b1e891b508768c10921feb0f288bd828d3b746919405ea762f8a1614ad4ec58243e0a092119625ca762b1a1d9ea94ec7a2419d60aeb06058582c2f961f8b0ae5821243bb21e510f5c5e2763d120b8b0b258212410e216a8a84ed02b413b1609d8fae87fac10361ff30605831ac11d61fab0a8682b54f63b1e3d0b618ae82d63b09910b9c52c763aca3a3112fc8768ac63b150b04858ff42fa3b0991368e574763e621ff8b68eda24419a216191281554762b1a092f04c8947b42e71591d8f9887932d23b17990fcc9bcb2e23b1e4d05848980c2ad5411d993e8754afc3b0c8d04a787c34111a154f050e8564462ea58d4bd0ec88dc79715a1d8ebc8563c3d1e23f90be282644c7a20b7abe0ec7c8c16f608671d3c5307613120abb0afd82324154a0b510b3c560763d1215c504248327483c2087130768204ca7d95fedbec288802dfdb08dd05bd85a9c7a960cd8b3f6dd7549dd947ed853882662f7db2bff0b4883342d7db4d6d05528d50ae7db09410b4054fb610023a31043885aa42ca21681060c82cc42c120a610ba087f5414fa090d0b61821d2e3db2bff0668547b62f720cd0b0f6c2ec42d1141ed85c59adb43fe616c3173e53bb613121cf92796888043bce17e7040b85e6c14b6155b0eed820ec2a761ebb0b4482a241192676d0f5482ec42b820cd0bc76c788cf03158ed979f8794ad1db08bb055d85e6c14b66f6cb076c7d7411d61e3d04099e262dedb157b057385a9cad91576db1b28bf7acedb0989169b85ac411915b6da63682a22d6db1f5d05c587e2c3fe6160b0ff582bac416d5d6d8b7c83212dadb1f250642535b613121d53055d85c9c2fce08c91b9c85572d2db2ea70f458302c2c5617f8b0b6c237418b60b7b05c385a9c2b7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e722d9c5e6c14b6158737e95a6ce11f20a2ea4d9c2e1ccf5971b3854e85a74e73961b38b4696eb4c26674b3052d82e1cda6576b385cd8316c12b620ff0bcd8296c2ab60ae70bf387a9cc73962b38bf6821543e997cb38ea9857cc3de61532a659d9f4ce9670c5b10a48296c157617e721368a582d16715530ff58306c3fe6160b0f8d8746ca8695f338f229c982de671feb040d8306c14361ff306058582c3c160b8b0b158746c1156313f0bc950cce11ba67d334889b4ce11ba1fb50bda8315414aa4533aa36856f2f2671fb50bda85954b2f149338f3897f52e2670989055d9bc0ac2670abb0b9385f9c9f3a2960b719c26249866159f361999674f186586934768296c151216890bed8289c2e4e2e7f1d7f97c62d86709832a19530ce2b1a7a1d385a550cee8ba62dcb219c554c18d60a6b0ff98302c3fd6089b27e9540ce148a09832de6500ce65027fd3852d97f4e170e6fd3a06e8cc0a9fa71da31e6f82e8aafa7156d0acf59f4e19c21de10f205ef4e2f8a08c8ade9d047464216bd38bcd8296c11760b3b22d158f4ee55a1d5905ac820043a120b090b90823042d0165d3840087d7415d23742ace9c20043eba6ad3048a854543bde0ab50b55856ac3fe61e0b0f8d82c6c6ef25a630aa99ad4c73b16ad3840087d743ffe5553067482ba42dd21ee904f482a5c126e1d370bc787e3c149e174f046785b3c3b9e17dd047493d4c2b0a16f304a291d4a9ea74493042299d4aaea77b53046e59d4e740647539ba1877daf6a75ce33bf187902d6a73cdf1c4752d4e3e461de710a685e6c3a8e1d8cbea9c29cc163a6becb6a9c7d7415aa255730165554e12b261930f5b96e4c94a616f323295254e3eba16ab04d5856ac3fe6160b0f05823ac18360b1b0f1e88ec43b4546538fae91d0c2d562a6704d55294e3eba16f324298ff44148a17f3048587fcc2a161feb048d87bac17461da3062985b0c4569485384229414ae0a72cf911005414e8f261ff30bf9831ac11d673cd0f05856ac10d60a1b368951e4e1296172b117956e4e10020b650f329ae44192a0cb105298246c16361ff30f0585fcc2b5616810f9a854841569599385f985514b885499385f99710ca327722313d05864e10021e892f8982f443fa20831050082404b1260809253694a4c3aca0c650f329a5b2a5272fdf0b6182e8c3fd60c1b0ff98582c11d61d1b05228a69a8927377925c187c6ab12716f330b183254156a1e610b858302c2ad61e4caf89dd68cd2c60b651bbc94d0c3e36089b064d8ff443fe60c0b0b0585aac2f561feb053582bacda2708010fae89c3c3c7a0ad5051187cd4134616950b3a9ee8c2c427c5cb089c7d743c461de306298246c3a361ff30b0585fcc18d608eb05f58306c721e2a810b515484e879a1552b109c776c2fb6179b052d822ec16764c5cba09d604c2b7a1f99053c9e04e100609d8ac09c7864f3aa0b38a409c749c2e4e1f270bcd8296c3cb60b9b059d87f6c7d1977e38bcc87544dfda09d90401879e2b7c71dd91a955af8e3eba15531fe887e8414c217f304058282c121653430ff98302c2c16150b0ebc8222c2d5617ab0ff582a2c14d60c9b0f759418c152a0b350f1e8288c2d461ec305ba859d42da650c304868327412a162e385119590c66117ce3b47199fb2b9c716190b4887ce299c709890ae8827442aa20ca10464820a4111168e384c4823742bd21de905f487d3c139e17cf059e822f4f83a0a5b055d857ec2fce2201194f875e4b43a158f046482a9416a20878aeb1c7504dac70b4104025358e17e61d6d32ce961a4d1da57e92b519a08ad2c76c63064a9f98c3e6a6163bca18799461a17e63840085484f7460b413531823ac3fe6091b194f9698e3cca0a52b531c7d7484c61e6515c785b0c7f1142638fae8bb3c2d862b8eb631cff4414c217f3048587fcc2a16088b0b5585eac3fd61eeb20315418e3e6a6fa30fae5018e3eba0c950f9a9be8e15aa1e3d0b619408c141a16a2a3d1da47411b97ba38400879847c8a1680a5d1c5e643c8173a38f919e754178563a38f91821e42cf21f9905915b68e2c3216910a9c5d68ef0460b650f3298a8a8b471e6d262e5e68e192a0ab50b55856ac3fe61e0b0bf982e2c2b165c22af51c26243aa60cc5056285852ad4709890ea987db411da16d70fa78297c2d7e09bf215158a8e61a24742a151c55743a4e17270bcd8296c173627a12a345928e4a060cd0a251c5bec983a17c5358e5a28e3a12732305845c28e13120a890b448b9fcbb397f2386688ed84a8d16f2385cc9b5b29e471e890e9482d4410920cd10458827b43e221fc8a591c2f84cfd97323840087a242a620b3115d85f48ecb3a57e934769608a9a470989055d853ec2bf60b0705138249c2e4e156727119f88c1192412385528badafc470989062485f14c7994e238ea99afb42aba1ed30b529ea743a395a23842485b4c3c4641e0b911c316c59f25bc2b111c20043d1216711c585708e3a1208010f4482c243a62270515d85108e18b627a0bc11cb13c8e855823ac349a08e14b60a270b9393f0aa0471e890b618e60457420bc906485bf0e3e820a7ca7e1c26247afa78c33aea82a245cfe5c6cade1c2e6c12b6179b0aad82b9c3d4e6542a1e1c23741736095b0bcd8556c15ce1ea71ba0856f43ca61e130e898d50cd7da0aa539ea5870e95861f5ca0e1c5a2c2d561d09065a8e8142f622d85046a87f7c546e1f6ead61d730c77a258c2a561c202c12160c0b0a85829ac3dd670c2ae61cef442fe63fd13a61cc34410020ab51b47832d2f1871d6d38e45630e3eba0c6b04759c30ef8ba1e3ca861c7d742fe6080b048587fcc1816150b0bd5829ac3dd65542a3a1c20043eba0ab5065a82a542d2a4242a9a1cb93c3d86155305059fc644f1e160b06118a27aaa877c5d3d8e5950e2cda374121ce5e50e3eba15530b55826ac711e1ff30b05823ac3e360c1b3721c2e8c2d861ec3123b5590e3eba15530f7e8278c493e16a2b521c200414a66a0d048d832c456a142438b6a82b545f015c43a9c18affca506) (ReplayFast.packedGroup 6 0x7a9ba84d8294ab5370c9b0b4d87fcc2c16150b0b458282c109668a2ae4dc2a34ee065552a64dc3234b79a340eaa4dc2cb43b5a2357044782a3c161e0bf730ce5c26e3fc20c1ea84dc246c2e3631830ff98542c10d217f30ec58aceaae371fe104a759c6e2fb20878a38dc948c14a61e890aa98246c2a361d1b0b8d87fcc1816160b0a8582e2c2a56099b0f958762c74624e1b0b69824943bc61f650ae28212410e2090904fc82c129c371e890ee287b0c11661ded2c605e86e3f0e155b0fbd5a86ec5d608dca50dc22342ead721b840087d743ffe0a53048d8546c2e361ff306058542c2fe60b8b0ab58762c87d61e15048a8745412ae1fb70b2785fbc18be165f0aaf87d7c173e1e4d047482a3439f21f310acf8583c3fc27ceaa1f5c7ffc39f2088d0b3b879dc2a9e1f57061f85e7c127e1757041f8587c2c7e08e9277582e8417c2150f0f9889a229dd766eb3e758323415bd66eb9d9390bac2a1d7aeb8ab682514b9165a352e71877945cfd62eb8ef48a8e285d764eb04005f3ae1012156d20d55b3ae2aa60b530ee287bb4a42564eb9d1887cc456e62b3b048482d04728970eb840087a242aa60b530ee2884043c4a08490458857b43f920805153487d0415860a18a5b5c75c417aa17cca9b5c7ffcd8aa15ad0f969a2b4169e085f0abb8335c3a7e173f0a9f822fc123e1f6920b593eb4f755616b8e7c906aa82d774b32f355f9aed7564c32af35c22343fbd6e6b8fff9dc0cb4d6340f362a87cb42b1a1d3ead35c7ffc2cfe526b2445874faa4d76c6b2a35589ae2dbe5c6b04875f1aee96641acae35ce8c4bd596c6b9a079b154102268acaa35de1acd0d6488b0abb5e1ae91160cd6ac35c2514b669686ba1d58db54fb160a53362a87cb4d15a0b4f042f85cfc2a7e08bf048f87da4f75741ab047c874bad7571fe511008f2e415123fd70ef350eaebb56488b042f576ae9b56488b05a7536ae470a08e938d5556ae13121d53055d85c9c55821f6d047687972e35761ab24458247ac357688b3555506ae128a4cf2bf55c7d742aa6091b0e8d87fcc2c1608eb0f8d8306cdc861da2b555d4aacb156488b0b9f54aae13121d530fb6823b410de095d0e9387c9c165e179b0f2d82e6c638558ab99408296c18b60b8727959b154681d40aba9e5894ec5b06708b16eb53caec6567b2b1100930ac91161fdebd95c779ce0ba179b0bd78776c677e1fceb195d74ac4402705d3115574aeb2560ba30b6187b0caeda41110ad69f8acd159592b860d944d42c1609770e8d9f62c3a1e7e2baa1987914c456253b0bae85bb4c05a081b389a8302c133674f334598299497a9622b8fd7944d4c0597c2b846e87ed490da17b4a615c29d48056642aaa15c5bd42eb9642ba6e5873e413121d53066282b14141e09451f709bf4a80575e7327e59d2cc168a6d4aa7e5d372c168a7d8b1b6a826bc86661779065385e6c3bb62d82a9e5cb60c7d6622371f485f72e3ef22696aee5ce8c42b5a63d2a6e5da72c8996718b0f8f821fc108a64caace5c7c944a6969cb846e8754c2af21d7938c5859bc115e0b430ba18230c2c6644a30ec8823a414b658d5062d8776c17b6179b042d87bec15f617390ef2823942f8a23e10b3c5932ea19644cb840a8305417ca08f92f39822bcd2e550cb846e8754ce3161e4305a185d0c3e8608c30b198775c2d9e155f0a9e85cf42ba617d304749352c128a088f0b799b52e40ee7d8aa6a5c5bcc1312478b04478564cb096166f1b6a9a92c17361f9b062d85e6c10b60a5b0eed854ec13b60abb04e89338cb9161ea90ba85a92ec496670b0b9f87cb414a5624b84c4854ec1676179b052d822ec2fb615d104e89112e2b221e9115005612e1172366b052d8316c16767b0b39855012e6bbe7f8b862d82dec170e09d90bda87ed42b4271f0a3c5d4e2c18b60a5b3ec58db546cd6166ea9c5d762c6daa7d8aa1c5c5a843c817d8b8ad68294abb1709890b378b60c4a761ddb05ed85e6c10b608bb0f7d8791cb215718b84c48754cf5161f6d047695a2cbce6095d0ff2953caad170a150bf2953cc3cb97a8ba54585f94f2e62ac0a545c2374d2e67b730ff285e0c18867bacae45c7da4128a0a88a645c54ec2e76179b0f2d82e6c194e178721995a22e117e488b8f96927d2e1170a1d0bae5422e13120cbb0f2382324143a082905fa53c2e13120b5d0ad48c992ce170a8936f985a22f6170a890b449b7cca26a173eb985c26243b467a0b0a9d874ec1676179b042d8296c11761efb0f2385c9cb2177e0b0bae82d74143a08c905d4876a42cf17e0b8f72859e418f20aa10f20829543bea1f9104575e82e151216892f7987b94f3e60a5b05c385d9c19ce3adf0fb19b7cc2e7e16930f96879fc47be0c530abf8246c2ffe1ff30f65876ac17b20875063f829fc3afe0b7f0bbf87dfc11fe14ff0e7f82bfc2dfe1eff04ff857fc3bfe0bff04bf5b7ce19e2397f0f20822ec14aa15c13bce5e7ce13120abb0afd8e5fc2cf2384d063c87aa4173239feaf79c2624b5e60a5b055d85c9c2eba0b5d050e9a1b2b5e7093b04c382e1ce46a1e23051187904713e0cf10f9685cfa99e74db33a2e5d3cede6668b2aa79dff4c2e4d64f385c3921ca89e717e722b95e3ce11ba15870bc387e1c2f361e5b0aad82e6c194e173b0fbd8790415121ea13488827628ee734b904ad5edcec36674b311008779c2fce179b052d8561c2d4e6d32aeb9c56d42b0e0b870bcd8296c3bce45739100984caf2e708bb22d982aead2e774b33639525ce3f1644731b50545ce3aa60c4f0fa785f3cc1815e7384c48754c3eda08ed0fa785afc137e083f0aae85a343a4e17270bcd8296c17360ca73239571ce126a15b4b639d36ccc2665bad052d991ce170e4332a239c97444b4d7873853c82b9412f16873959b89e3a90e716a721995c1ce3df609fb0bcd8216c3a4e0cbb05f39be729f674fad24d95dece11d60aeb0f7587fcc2c16150b0b4587e2c121668a2a9d9c7ffcc76708f90b9750ece6c061f92bed9c583c130657d2b6d9c23e43d1d4db3860a888043bce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4067840085aac3fd60ab5065a92eec3b46370904ca828343c1a61c30b4052e9e10021f5d3ed382ba42de63742bed3c7d742aa646a70fee820f42bae08f70aee87d4c2bbe16f33cd68d0e43fd60c1b0ff98582c2fe6161b04c58746c7fa22bd9062951a9e954e1fd73b81832343aad4aa78fae93c9c147a16f7305382f7af94f080131dd9629c2d02167104ea82f3416d65c070bb55629e2e6209950f269c4745112096ab053c20043d1216f33b3c8f1c480754f278ac995c1c2b3e0c77060f87b7c3bbe17df04a7829dc3b3e16f30e7c9349c15be6d2784469d9229a4f084d3a6382e84a78e176d04c4823743aa665c705ce83074143a60270f4087a4465b215d10a998776c17b6179b042d883c4117617bb04238329c3c8e08c9063a87a9465560baf05a885ea43f9a23c304118748c3d4615bd0661875543be96027b7e385e6c3bb654070ae85bf1e13121d5305cd822ec2f761de73ce387904119215330f7888282a78f17c70fe385e6c14b617db36e3c27442ba275c78f4885644f38d65c7ace38caac175d79c798eb82622b38f09890ea988e5c429a366b0eae8296c2d3a0a9d062d82a1c2a662d830eed82f6c2f36085b045d8211c2b761e47050b8232418ea475b0ac89d51c58f174c784c48754cb4f65e47272388e5c429a366b052d8316c150e2d830eed82f6c2f36085b045d85eec108e15bb0f238285c18ea654723ad875743d22169d054e857d4119215333aa3c7f04104a1528b2a3c26243aa60b9d060e828742a6608c90b5282d442f5217b118385791e446223d131355391ef30e5c4713d082e6c18b6179b052d8221c2c8e1d27060b82aec188e17e723ad5711e13121e9104e087b04db0e48470eae85a74153a504704645211e3a4e3c0905935411e3aa65b870bcd8211c3bce0c750a99857d4104a15470a948796c17755b878ea9826ec2c8e687b0a948291c104a1e5b0ff3854cadb0f08bb0b5d85e6c3cb6164705238ee42f30f098905ce83074143a7e8705a882324b0f60ababf43d3a1c4f4248192c4353a1e13121e9104e087b443bb60bdb0bcd8216c117617bb04238791c11920c750efa82a94198617a9107887f343d46082311e15621e4f420b9b062d85e6c14b61ddb04dd8221c2c8e0abb06239800c125d5707a18387e8414c273073a8382004dc0e1680b983c200419024a6d33ad50c1e10024d070640929b4fb354d07b2839d41e2de60c8d28195941e837673daa283c20043d120bd10be8929b447a2726ca883c2ff42b3161078bb28e8c44bf24ffaaf03c2a34aaa56e078bf98282c12161ff30b058542c3fd60c9b0f759c81a940f0b9929035c81e191a6872a903c7c94150962078bcd85a1a840f08fb0f7d99c6ab80f1ff3060585a2c2f165c6aaa03c7644125d64078e7c85514833a37410b5387a9c14b6155b19408256c4f417ffb8521855143ca56ffb8ad085ed29ff7088d30165dfee111a49f4abfdc5d5416fa0bf4a3fdddbec65b57bfbab8d8551477896bfba2fd82e6c18b6095b0bcd8296c2ab615870b238311c3d4e3f65063a8cb6a8bf71f230f208b60c3aa21ddb0bed85e6c14b61efb0f3382e1c2cf22b6505915dbee3c8e2b210bae59bee3ef22d82a37dc23743aa61fe123bd8d9ac2a660a5b060e8316c16f616a70f208b60c3aa217990eed82f6c2f36085b047d87bec108e1e472bbd85f6410f20ce504ec9cde443b1777b8b9888222aef71d910ee18b4528ef716a5046e87f846cd60a5b062d85a9c3c822d830ea885e643bb60bdb0bcd8216c11f61efb057d821e43cf217d90e9196cd43b2215bd04f28570c3c321f38a73dc23ac15d61ff30b0585a2c3f162f08ad3dcc364175d6a7b85469674a94f709890bae8d4243a4e1f270bcd8796c11761fdb3a3dc27442ba215511498511ee2a8a607abc3dc5f9cb0f70a5b22115a1ee143a0c75163c5c1ee3c8225010eed581eebdba1fcf1b358296cdf770c5b05bd85a9c426e374123d182762f7771de710a685e6c72b54bbb864685b54196953bbba5989e82c77717f3050587fcc2c16168b0fc5971aaeb7708010f4487a8cf35a1feb060d87fcc2c1617f305c58262c5e6141bb840087a242eca37790f8d8326c2d361ff30b058542c2d160a0b04258bcc2e57709890ea98564ca936084d2b9d87db415da174f0fa78317c157e1ebf13d09726c1736083f0bcd82cbc110e16470ec882fd42bea15c30baa55ceee6761dd70a7b85b3c2abe088f05229cf6ae677655b219d9b66cea75433b840087d74122a15151868822d2ea770801331d87f5c2dee767906478246c2e3626890ff98542c2e621d310bf982e2c3b163cc125ed85a02cc771f5d0aa99b56ce8765c3b0aa18575c11ee0a3f054692c74f3455c3bae4d859dc2eae73daba1dd40ec4f420c5b052d85f9ce07608370f7b9cf6ae077220136ed540ee192e153739ed500ee1236171b134487fcc2a1617310e9885fcc17161d8b0b408212497b73a311e7c5cf6e10021e8913e8882244462273118385b76e3eba15530ea982e6c18b674b30bcd8296c110e16470be38749c182e0abb062385f9c2eda475b0b76830742a661db3226d8250c2a8615d7047b83234963a16a30ff58306c3fe6160b0bf982e2c13165c22a26dd9d6c3aca0c6505298a9a41236171b055187fcc2a1677030bf982e2c3b162ea72e1159d6ebb360a52a3adc26243aa61d5d0b4e82a7418ea08c90a998b1e4104a3cd10baa5b56e3e1e5c9b0a8798e6c9935655b84c48754c3e4615850f328291450ee160f054782fdc3bee1f0f064789e84b9360b9b0fcd8316c2a1e179b042d8296c89e616470be38749c3ff60967048b82aec188e17e70bb688804af360b9d050e830741192153316ac827c4192609850fb982e6418b21722abcdc26243aba169d063a82324191a2c4f163c822541569639b8ebc9d66a873762230e845f66e191a765caecdc323440ed6d9bb2e9877da9b370c8d3b815d66e111e0a8f058782fdc2fee1ff713d082e6c18b6179b052d8776c137608870b238749c15760c470bf388804c005) (ReplayFast.packedGroup 6 0x6b772c6787dbc108a404f11009893ca49d58cf8bc29013c440208dd0ea99493c3af20c650bd7854bc472e5e3739278543cb49e0a5b062d82cec16f616a716818776c17b6179b042d822ec15f645a305298546c1816162b37279599c19b215bd0bcc9e7543c825ce30fe28df5adc9f08010ff485864100a1e4106589e93e14421680ad27c5f6c62da2be10ae85c93e7fa27a9aa927dc86ce801624f84c48754c3af217af0a9787c9417322f970fe285f144d06153318b68232414b61e9d05bd8ffca809f214d240785ebabf1f1d172f03879da9f1f0a75042291e3aaf1f0a4505fb59e3e19422090a3c7d366c1312590f23fb8774418620a310aa4875242b6e0af70afb97a3c11e60c1511008779c2f361ddb0a9d87cdc3b22650f0ae8878dcfd1f0ba13d4d57a3e2de6628f354796a3c3c6e76670ebc87594d5ed5a8f85f094a3ad51f0ba11638878dca51f790f149c58a3ee61e0ba10e7c9bd9c3af21f370ec8857442fb60a5b059d9943c3c6e488f8fd08ff4410160a0b04858302c2c16150b0545829ac17561eeb043a87a243eba0c8d2e61909dae61f1cf929b3875e43aca6af70f9b878dc3b220be11b1c9943e128a0be104445e43e3b221f36ac87c262410820c410a88874441622171105a485d2418ae17d7051b873e43da21ddb05ed85e6c10b61efb06538779c15f61e4704cb823743aa6700f0a9995fdc2b7a480f0ecb85a943f320878a407c75e4eccd700f860e8770c17e9600f846e95fdc2b7a1f99043c9e1cc19ca7812abfbc570c3c320b38a3fbc23743aa65ee70abc875e43aca0b650632903dc162a1f150bdb82fbc3fde0a5f05af8337c742246f70ae88a9e43bb60bdb0b76830742f36085b0ef38791c2a661df50ed9883928def0ba105f08783cd5ef08010f4487d74191a5cc31ae887fcc19161dab0635823ac10ea1e3d2d61987e415aa0aa9065a825442b561d211702503de11ba73770af4877a4109e0c4f0fa782cf4117a158f25bb9adde174278e6a5bbda39c6cd57377846e8754cf82e7a7705a185d0c3e8608c30f19854f42cde27e104579128c14b60c5b054389e842ba20bdb042d82bec3c8e0b3905fa877d42c3217ed0baa5e9de826e5bb7263b82d14136e0be13d4d8283a84ef1e3d2d61987e415520950a63bc9e8417c216e105cd8316c2f360a5b0eed826ec110e16470e9382aec188e17e73ddb888048f6e60030f579cd9a8f6f0c2f39b35eede2d3e7366addbc23743aa66eb73ddd96adc3dee169f0e9e87cf413a60bd304b782abc6cd60a5b062d82dec10ce15930f919ea6c2c8654e704a289d5cf8396eb784c48754c198a0ac50f6287f4cc6ae09aead5bd4f1cf77647671100911ecf96e59570fe75f2de131208dd0ea9876442ba257670eed82f6c2fb61fdb0bcd8216c14b61e5b045d85eec11f61efb04238329c3ab60c3b0add82bec2c0e1e4705bd85c1c18ea6b173a4b83074143a17ed213687f642a6608c90f5299d5c2c323d5136d182ce42b7a09e5057a88742826f0ba10ac9918dabc6f17f3048587fcc2a16091b0f758a69a8c6f08dd0ea987c8ce3ae0a330f7b874f43e7a09d305e9825bc155e7bbb06468d9ac3b220a5b0ae88316c16f608670eed82f6c2c86179b042d87bec3cce0afb059192f5c3c821d510bcc9f07419ca1e78a5ebc7d742c3215d904f282514b9c654e706619730c7fa217f3048587fcc2a161feb0f759275e6f8a16a2b8ebc262411ba1d53228b91d5c3f9e09af0ec894f1cf77647672bb3857443bb60bdb0bed85e6c10b60a5b045d823ec108e0ca70add82bec3c8e0b7b0fec831d4d62e0c1d050e85fb484da1533046487a94ceae6da30b0c8f54413ca3bd8b3abde71cf62d475784c48754cb2ae0cc5056287b143fa663578517876442ba21ddb05ed85e6c10b60b9b0f7d8799c15f66216acabc2624472e53c710a68b65c6cd60a5b062d82d6c14760b7b054385a9c2b4e176716c1902ac3bb60bdb0bcd8216c117617bb047d87bec108e15bb057d8791c14ce0c753a4b85f64191a69970eae95e5c3d2215910f2082324f38e179905529081aaf2f08dd0ea987c8c2bea0bf505be856f42f861f990f699965c3c8251670ea882eb4840e0aa50ece5965e2aaa08212ce39599c2ed9699784c4823743aa60c1d050e85fb484da1533046485a9416a220f13d8b859e4840e1e9113288208c3a4647a3046c85a8c2b7a0ce306618755439f9749784c48754c3b226b17060e828742fda426d0a99823242d4a0b510bd49ec5c4ca2161904f287c243e7215b118725ec5edf8e2f150bb65ac5e13121d530afa8757417ea1dc30a9987a74119217c50a9487f043a9a4d66a28bc7b943bca09f3288b87644822e15d0a88bc7f3c145e25e6a08bc26243aa61ddb05ed85e6c10b60b9b0f7d8799c3bce0afb110087b14135e0a2f310bd8e8cdb462502be0bc262411ba1d530fb6823b415da09330a8f85afc137e086f059787644191a61e705d0857443bb60bdb0bed87f6c2f36085b052d8796c173608fb0f7d8329c3c8e0b7b0f9382fd43aba15c30f7287f942b7a26511f6b8d5443f321e410401828e43aa20a78b0f3de39c54f20895146857b9eecce1eb73b7353b9eadce2200bb73d719c8ccd56e784c48779c102e32d90bcd8556c3bb61ebb3a3d54b9e3bce0817196c85e6c2ab61ddb0a9d87aec99c554e78ea982a3c111e1532bc73c2f84e6cd58e78f5087962d1cf0a5b05bd8219c3e461cf911fc85b642a8a1642b7b3de99c9ccd4f67b3ce8b7faeecf17c50a9c55d9e2ba23ad9253d51d9e3a4e1f270bcd8796c3fb66dc6b9b3c5b84e575536786469766c90ce309ebeb3cb7cc2bb15d67bb8182a342ead4d678ac8857443bb60bdb0bcd8216c108e0c870f23831d482cd5167846e95fec2be94167846e828742b2257fb163c5399e8cce76678b7999d6aaccf09451aa85999ebc0e150ea333c5bcc9b117a67840492e9c3f2e1eb70bc7877bc2e3e0a9f040f9719e2de61f5d06468b1c480ce1ff30bf9823ac90ce74c30f1e5219e3eba0cdd056a9254c1969))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7905b283194aa7e0b92e100f800417420945064785bcc1726091b0a8d8746c3fe60c0b0b0585fcc1716152b0ba5858ac183672ad1d189ea2c2c8a1e3f04f7822343b4615232ee68af8c2b4a1d04f000c5bcc1726509b30bf6000639f21fe1201957ffe3eba15530fff854d4b27e17a30fd18218c18c608d3066987f5c186e16f704fb82f3c3d3e08df0f5f821fc2dba0bbf0474873e4d3fd59ff84c6913cad3ff0845040090cfccefe08f30ff2888043bce17e70bcd8296c14a6153b062d8246c16361ff30f0585fcc16d615ab3fbf9a3fca9fe0c8f134483234817d54ffb3ce9aeacfb0a1f0d1b2887cfad1ff165d30538323ccf3a52e72b3f878fafeff0ba11e388323cccfe1f3f04369f612ceff607f0b798294c12361d1b058d87fcc2c161e0b0bf982dac183615ab20bf929fc8afe3c7130bf515fe10020c8d25dd82ad42d020cc11344985fe128a0c8ea0bfd829c191e086d0f9f999fc191a3650ab3fc2a349e05667f84008323419aa1f35193782f3294ff427f05d08f1c4cfda0c8ea13fc2004191a2e3125dd82ad43cde16810b4a878fc131a53bb343fc2634e96640aab83fc26343b225766b03fc25642a8a763f064790efc17423fd10fd0829842fe61ff305a5828acf17e1e6f144585994bb9943bfaf9f9e2fc3cde44bf0f86826343c7e1523315f8b8c43f4a16650bb297afc2fe61ff305a5828acbb995ebf8400922fc3fe60b8b0f6582f2c3bb23c390f5c85a043ca2169516bc8f302c57f08010ff58306c3fe6160b0bf9826ac156a4bbb17bc512fe974e469cbc5fc22e4d17d58bf84c68d9aad17f4d3f0657522fe1002168b0b5582c24817f0ab525dd8d8c2be7f27a105cd8316c12b6179b052d8556cf94e0ae70bf387a9c3e7e37410fd694e72867f0b7905b283194aa7e7678a69fd710c131a447aaa9fc546c1816174b0b1597732b27f1f5d0aa99e8fc12861543168582d943cca0c8d27865b8fe39f2763ea71fcf0e42b31763f8404875b417c2443f26b15e8fe3ffe66af0edf85efc3dae09d70bbb87ddc199e1d1f058f8797c197e5ddf04229d99a887f09892bf49a3b4e39275d505448232416e21ea90f2087a44fe456fdf862d93f7e16f616a7273755f7eafd2546938e485a2415120a5b0bed8da32e7bf098906128ffec12521ff4beefdf2cc2c295ddf8fff855e43af21d6505b282e943cca0c6f0b97943bc9dbe0ba105f09a9ecd5ee170ebf6fc26243ad21e69046453b7e131208dd206f85b942bca1d690f348232411760cbb055d94a0c2f36085b052d855ec39f609fb062d85a9caea64e6f0b3e8b7cc2c0608031aa8828e418f140df84c4823742aa61d530fff9fdbc14ea1d91234f87b943bca7f9f05cd87e6c18b6095b0bcd8216c14b6155b0eed826ec2af61cfb04438591c13f60abb062385f9c3d4e0c75066882d44119255cf0b8799a343fd21e190b0c856f415fa1f9904ec8200c18f20a3912919517c123a15330ed99e17c2da5545f8a9485fd42d621754bc2fc7d7414a6091b0ff9823ac3c7a0ac30f4a8fe22ff3f1f232acf83344e3da1ddb05ed85f6c7dae179b042d8296c3df60ca7057d82dec10ce600f2ba99e7542c860a391aa85567e13121fff05a8875443c821619264f8296c15761dbb0b7d9693c11921f390e7a854a4ab9e0ab10b8751a7e13125aef300f95c7c16a21d510f2085864993e0a5b055d9ef4cd1214c9f84c4823743ffe0b5b05bd85a9c2bb20cd91aa8876e42b7a55cf1ea8825f42e1e1cfb061082ac44c21571f84c4823743aa61fff06689c7b43bb60bdb0bed87f6c7dae179b042d8296c3cb608bb0bdd823ec3df60ca70ef38756c15f60b3b05bd87f1c2e0e600f0b0a87f142f8a08391ba8854cc1192355105cc85e64177215bd05778790412fa0c212f1b9c93c14a6170f048d87ac46b7e1ff305b6874fc2a560a890ff18c4d2c03f09890ea987ffc11ca0aa50b529b5bc14b60b7b0b5385d9c9cde37412f1b9c93c2e1e66ef06688776c17b6179b042d822ec3df61de70add82bec142e08c93007854cc199252c90adc8770c123a0cd90ad9854a43c32351ab377c75443f72396d0f2056bbe13121d5305cd8316c2f360a5b0eed873ec2a0e0abb0bf38334416a208c90be2858542d4a17b90a998770c2e7150ef8fff82514f59e170ebfb7c7ffc187e6a7b054682e84aadd576f8aa985b4c54d61de306298246c3fe6152b21448c4d4163a17a8beb7c21e418720cd8b6b7c5f6c157617e7269e555be3ffe1f2335f192d4c2e1e09452bd79c9bc3b1a1f470f2d85c1cc2c6566f3837539be13b247a30aec559be2aa61d530fff87c942d4a0aef2c37854cae4df15530fff9debc5a061fdb0f2d85c1cc2c6706f047287c94506e0aef2c37c74cc4a4661130b695c1be2aa61d530b0a87f142a661db312919b3ac2da577afb9d782622af5f09890f9187b943bca79af0ec69f6bce75f0c5b1c528296c1892316cbed7c754c5a061ddb05ed85f6c2f36085b052d9fabaf35f1d530ea382d1c2e8e179b042d8296c17367eaf8f7d82bec14ce0b7b2ba9832cce74566af84749973c3e1a098d3b819554cbf1e179f049f859dc2a9e161f0b1f820fc143e1f572c9787b943bca1fe5060a877cc4402165d0ef382f9c2fce08170bcd8216c14b6155b0a9d855ec39f60c6704fd8316c3d764d2f0ebc85ebc2a5e27a13697dce8caea54d2fbb33829142f0a150f0fb789e84be65592fac17855141002782f110f855e43af21d650bd7854bc9326599305d082f844f4266670fcd8596c4e0a085b0f2d8771c158e178d20e187fcc2fe60b8b0b409708c69a24bbabc17c7994443d582f8b798887c3d1215790ebc82de43aca0ba5063287994cd9e55cf0a8782f84f9c6086d0fef9a834d4860a531118822c4123608490ff98594412e21f1d15fc5573e911e6af6b2e7d3e3cbf1e5d672f0385e7c127e16770aa78587c2c7e083f050f87d5cb59e15850b7999b3e128a66673d67d78dce49d5acf8e7c8564cb99d4acf862d82dec2d4e44012056884daf99f1f2510bc5733e2de6) (ReplayFast.packedGroup 6 0x95cd230c7ffc2e1e0b0f7c30eaa8570c31ead0487761866aa27d66cc30c20043d121f290b9482c343a6a6d530b6a85b0d83421680d030c23743e46d420c030c7c35df420c15110083235a241efa18646873e4111a0adf75d09b1536f43cb21362a75e86627e315ccbd0c2624157614fb0afd82c1c144e17270ab398f541191eba18ea98959c8ece4a7b79d0c2d74183a3db8e9d0c76b42d5a16def1d0c26344bcda3a18fae8332c15961ff30b05823ac183634390f1e6b68611ba1e810fe082ed43a060934ead0c7f9444022cf92d9a696863eba08dd0aa98208c3c460a230b69878f43e361dbd0ff9856f4123608350fcc85e4c3dc61f02e0d0c306414f981a18fae823742aa61d330b698788c2d460cc30b61878f415fa15bd0b2a878642ec61cfce350c788c5f1586a18aa9876cc153a16d30aae87b0c7fe9aaa18ac6aca8395431dd9705062a86e9e64ffaf950e20842aa5b2a1c95082515000192a184c4bb28414b60abb0b9385f9c44020b5d38d99a2b3d9430c5b05c385a9d78827c2b34566d28610021e890fae8548c2c4a1f650eec8f0e43d720ab90b4087944153208490f1e85f243b9216c30bca853d3c1431e890aa985e4d3e4215a50a9287495e7819f218fae8f0e4a20e0ab8e790d42742bb18f2185bd85a9c6606bc41284e65c86174625410b6187b0cd0498721d7209a2cbf64317f3048587fcc2a161feb0f75b6f0396431fe52ff662c8618b6705377e06cc87158208f30f72877943fca0c15110082fcc13e61df30ef382f9c2fce08170bcd8216c14b6155b0a9d855ec39f60c6704fd8316c3d76e1210f86a288504428920e490c20a4746d892193d0936cd62435fff6890d5b9d2243088d056f784873c420bcf046f97ffd3c020bdedf10c58643c324dd4cf10e38843d9e1d5f2fffbf4031c43f2210ebca28853442593f7310c2ebc129e092f13d088534aea6098d39d1668862a6aca212b8d88fe3944367d34a1062887244208dcf910c2375c842c2214910c2c542e2a5fff58a07088778428221afffbf086ae365172de10c9e85184208092fffa10842b1a7e6ac610dfb74bffe942104877508610060b22ca10c56349b65e421842782fbcbffee300c210c253c121e7d85393085dbc3b0a6e6ad410cb59d9381c8218b46975cb10430b8b0425907b43fe6150b0ff585a6c626dc02185a5828ac5969ffc18ba5858ac5969dfc1be9199fb33f8315230b5c7bf0613120b9b1932885242f3615a93ac275f062a4615250f5c79f062aa6313f5de071f06109e081f21998287b77830c130b6976f0658ce1f5ccde0c7a242aa61f650f1282495e78308490b69877b497a993c1a3fa82003c7831db30ef18788cfaa583c1840087a2447a20b090e84829c410e2168104988f623eb83094f0b468553bab8317f305058242c4f1e1ff30b058542c3fd6224eece0c291447a20908f4e0c296c18b681c0e4e0c2c1c2e4e296105ae826243aa65bd3190885dcc6e7981c1b3e997f4bfd83bc413e156fb062de6d100ef60c316c16f60b870b53903743c82bc4137fd87b63ad831e890584874243a621fb11ec461b0611ba0b150b8a856d43b3d9ac18bbc876bbd5835a9b0f8d6ab06738a0ad8e560c5de4f99d8ac1846e97ffde6821de905f4854dc109e1ecf05e78253c2b1aacc12bc782024d435acc184acb33061002571b0e7c85bcc577e2567052d82dec47f20ce504a28591417ee0b8f15b9af6042b1ecf410eb282e94f536f24104908788414a6091b0b8d87fcc2a16152b0ec5bf6046ebdcf4184c48754c8e36154f38398805c10f20c790a9982d443ae60b5d0e938294c2f362077045d9f8741191f3418f44ba5042f1217b7047b85bdc18ee158d4ea0858dc2fc2616acea0c202494da8d410ac2a00031a831cf90ff0a0004577e0a5b062d82dec170e16a715b9af1043fd2aa410bda7a50611bae60150a082c542e2ab141b94e8767c39f21fe11a3c685075b02158505f282795b882158d4720679063e626b90f720c5914101dae418f61877147d558e418ff0bd90611ba2bbf052d8316c16f60b870b53af105f4831fb50bdaaa904104214fd22996a907a48216d90ad087903e483080105a08a513a48308dd5e2087ed42f6a16d904aabf1062e0615bcde20da44411b9dc41840f8577c2de6dd8104008754c128a1645048785dbcbc6e2b73129187fa57b020baf5180a76048e360b410eb2831942d02092f0510829c4124215211078892a50f0239c312b388e5cef5e0bdb0bae8790410b616ed0b4882beca4261f390ed98a3930f031f5d0f8698b8c3c7a16c30b518294c3c462d1b048d85c6ca4261ff30a85877b43b1633437ec0c57e41211bd818ebc8caabbb030ba14ec0c2514f536090ed6c0c23757c0293010abc875e416ca0ba50632a7804103e15df05d7824bddd024d3f32039464c4f42098d0fcd8316c12b6085b052d8556c3c4e4d230f5390f0c6e82093d3b597ba079c0209890fae823743aa67e8f134ba8c043e1a7a9b2f1ba420414b617db055d876ec29f616fb058385c9c2fced8810a999b5bc6a866bed0e9987f1417360aa50bce8b46c2f3608c90abd82644ad12551d3346878c41986177d1254991442d4636b10f1e762063aa61db30f6985a942c2a17c5389985bb44a465212c840c316c16f6086727ef892a43ebafb010f1e8200415fa0a2337f682c642f320b990f2085dbc128217e30b4085f546611fb01840087c8c3b7a16c30b218d5443fd216191fc4879042e827a4ec980c564dda01e301cf008207b46030baf056f87de4d0fdfd01cf008577b7a0308010b10854841619ed01cf008207c2bbe16f30e7ca24059c02e90112b38bc0414b61fc7369382b7c8ece7cb704977a406174227a14880969eb12031f0d04c682b7da2037eab05296440618b60a5b2de98c8442d4a3cbcff00db49c2a1dbe01c700bb8053c03158d40007b806148a1cf96700d2c8c121d8e01eb008563439f2585ceb00db8fc3f0a090ef300c7d742aa61fa306318334c11be16dd0eee82f7c2b1a80010ac282f958402)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x152d0ece674c63e46093f0faa856d42d420c350591822fdf32277faf298c220c2f6a16a10ad0827445fe209d8ec98c2504152215d10eed82f6c2fb6179b042d8296c2ff608470ae3856ec15f60a6705bd85a142bde96310ad6b58c41106f6318fda820842bb1d63191e8b18c32c630a1d052a831d454f1c631840087c8c127e0bc35118854a43f3a092d2f1b87cc48e3608bf0b40875942ce20908d118c5f0584631f390557608c610021e8904c48bc0440f20a5b05bd8201c150e098705c38271c178e1ee777a885bcc148aa0d10ad6af74418920cc9111bb6e450fa209410548857443fb61e5b0f9382d742eba0b1d049485854144a5e370b408294c1236509b0ff9878842c420b8b0b258e8c456ed87d18f20aaf4413a215d10b50856449821abd18eed87f6c2f361e5b0b1387c9c16ba175d050e87d542b6afdd1861a876737ba31e8904c4b6b45bda21e4168e88776c3fb6179b0f2d822ec3e4e08c905ae874a42d3a0ba9045f85a14446215ef1d188212447a21e71113c7474613a215d13ce385a842f3615b50e93950ac3ea9ded1dd68a7b4613121ddb05ed87f6c2f36085b0f2d822ec184e1f27046482d742eba169d4cc86eb46774a0aaeed68d8acc127eccd104e88574565a21e5541286cb4613121e413ce382a842aa21d510bcd87a1419b208c918d28336c3c720c50e668c26243e461ddb05ed87f6c2f36085b0f2d822ec3df61e67061387c9c11920b2305ae85d742d3a1da905d4822fd3322fe513bfd683461106c0d18fda85ed413b215d90ad0820843c81ef518ac2833957ca2805179a8bc545cea208ad045f79d461312092d0a96830d42d3a1e410464822341176093f0bcd87a447261f35184c4859142bde16f35ec0825bc472e0b5d0baebc5458aa2fc510eed85e6c11761f316c288232418d2169d6ce0879c4117dc55185578b40c3bb60bdb0bcd8216c11761efb0f338309d62a1f1518664b614362a309890f91823242d3a0b510591a6645fca3f9910f206f94613129451045d832ec2f36085b0eed8209c3a4e09db04e88574416ba175d0ed4a54443c5208830b79bc9457b02096f1ce182abbe4a3ec510b56822fc2a5a0c350b5a8790504a315c105667f1477b02471b04b78b60c127dec518e8e822b42dea2d83045f856d4186a1750ca28ffa442f361efb0f33a6e44199280516c28c7a242c8a15ef0b79856b447a21f3105298246c3fe60b8b1d188ff0c10918051844187ed4112a16450b798969c2b5a15ef047585bac3e621ff30f05825ac12361e6b0f2687e4c3fc60b8cedc8c2074796d9b9184c487c8c11920b2378c882f6c3fb6085b0f2d8309c3e4e0b5d0bae85a743b5208bf4cc887905f3228d90e6c8c5ab4eff58d91845685914fff615ef0ff185bccb4d61f9310f98969bf3231d7904b7b66462f321e78ccc8c7a04126aa9919f6c856d414aa1d1cf8c8c262413a215d13ce3876a42aa20bc10496971cbfd231ddb0e938ec03bd23094504c4b644411e61ee5060aa6c456e2216890f18bfc446d1a1ddb05ed85f6c3fb662130bcd8216c14b61e5b045d8589c184e72610f938e5fc2bde08bf0bc287cb43fc61f93048d8546c3fe60c0b05c5858ac1956156b4248831241452c4918ece8257309231e8904c487d741192d6110e94856a41282084904ae857142dda1d1d04028553414ea0c7d0fca7fc4613120b9b062d85e6c14b61ddb055d82745924215d0db88c26242a760b3b0bcd8296c2fb609d10ae899e3c3d5224b8cd88c2a242a760b3b0b9d85e6c14b61e5b05cd822ec2ff617db0bc39892c2d0a304d04e885744127e15ef04b785e143af295110441b14432a231fb50bda82f048715c511a7fd8206c1816099b439076447d2221cf915fb7a447ec22be110b44bb8442d121cf904c48da34446e1fdb04648796c2b523a72df08c2cedbc230a5b0e7c8bc03dc2308bb0bcd8776c39f2368cfb08c2e6c7b424f0aeb08c2624173608bb2e36698463bb617db0bcd8296c173608bb059d8b7fcdcd5aa11a7fd822346ccefb210ff58206c1436f2a1321987fcc18161e0b0b25859ac11d6161b0f8d8566c3f56156b0af58266c11561cf9680885f94da4e0b2d7408b2044128a0b0ef408c7ffc128a170ee408eaa84128ab860f808c2c8c3cf1b0118bbc821bba0231fff657087d95b7c295616ff085da411d2170eeff0c26242aa61d5346f0823b419da0b0f0a9f877142da66435067782bc490c21ee30ae29dc43b7c308010f4487d742aa677fb4a7085b4c3d860bc50f99821242f261f1d05f1827342d521e3d0b2885a042f2a6fc30a7a63786131215530fffa6b857ac20c6f0e9f9f614ebb28aa1057787c9415e20a890a9d85e6c117617bb0bfda5b84da2216d37770829ccee220b1d0664823253dc30b510bd47bb863eba08dd0f7197a84130a1e3d0b2c9f5d32dc315530ea982d4c3a6615330bc98324cbd421612cd70c7ffc2e1ef861599072b863f520a654ab0a4b843d5a7666c970c7ffddac2dce1065f87b7d58c2158d2409773863ffebd6104ef831bda9c277fb0e9f9d76516c1d4e18f96b938329c315e33c76793862aa61fff05c6874fc109abf61368885b4cc86a0aef0f9282bc41512153b0bcd822ec2f7608c70ae38589c2f1adf60dfb0c7b0c7d55df618f448554c3b660b5373b082124ee221d290f71856741259e7618f448262419920ac90f648232416a217a9058e9a4d43b2a094cc5b0c7ffd7882e561057782e6415e209d9054485dec3cb6173adeb0ecc855542b7a12a197b5863ffe170f0ffb82c3c121e158d12f39f72b2ac30b2d0529795863ffe6d270596a918594c28e61065fa25843dbeac610ac6953cb12c315356f3087d7414466d110f1e87b0c3b7a0a95053e87fa5b0c1de618f44a618410921ec9321a97f331cc31ead046e87ffcdcd67d853aecaa98413be0c6f5e209cde42bb215bd0f0c85cbb54c322012a19729862af60b7b0bbd85e6c14b61e5b05cd822ec2e4e173b054485a243d5aac611cbf9b9ab58c309890ea987ffc3eda08ed065f87b7c2b1a) (ReplayFast.packedGroup 6 0x16dee864c243c2f5a1d0ef064c7c34681da0c9862d99f4d1e4180c9a499875bbfe9309451d016fd2610022d570fae67d261022156d33f66bd2612421598e7a4c260d1692156d04976dd262bc61d25402465d2793828b21052d82cec12f60b7b0b539bf7cb916168904ecb3c85bb118b49cb24824bbe69316910f7887903a6930c5b13d08fd5bc6930be13ec29bf7c7dae0a5b055d82c1c144e17273441a5e849c460b9b0664885741322179d0bcd9b6442a762e7efca4c27144dd9b94984d6acc83b29314f90f9c665279b12b7a159906a5262f36085b0abd82a9d788209d8e8a4c329c2d4e1ea70bcd8296c2ab61ddb055d8256c60999e4984748d70c8359ae49db2485a24e1468f8926916d9262a7684490b9d6592611d29e00f324eaa856641a649862da3c838c931ddf0b46858fbf493be21046e6e92714921f0d5524b0923d49315c526f46a926151ade910bef629278492be890ac685f7c13061ead2aa96892615e26e6ae124e4624127d82498a9d85cec2f361e5b05cd85dec2f0e09d97b1892e8be89308dd058a85c5414be0b5f0bcfb20843b3d84498bcd8796c194e177b43c4661261736095b0bcd8556c2af61ea743c46c1263d120b8b0f6582f2d5b120848e024c788d0093171d05397fe26131216690ab4823233f131d3f77c4c554c3e5a286721d963e26ebb287890abd85dec2f361e5b05cd85cec6bfd8789846e9cde47a9615d8edc4c7d742f7a0804f5c4c7a04b1da1eb10558ab684c40e2f36e9c4c7ed42f6a1fc1116f68e263f0e78f30aad85f043ef615d8eec4c8e04b1cd9d898bbc9beebdb131ead59906b6263bb2d7c0e6c4c251439f267ecfac4c23743aa60b430fa1878cc65b6164735e98251bf31308dd0ea982d0c3e861ddf0b4691feb93130cc704e387e341999b1898aeb87f5cee05918984c6afa23c313098d75d0686262aa617a504929386c2da5be89846e8754c2f460a630b318798c12c60833041b87bdc3b9e169f0faf87efc3a7a1f3d04e982f4d151217df04c1b2a263d5a5ffec544c26242a6ade910547b25c42f62f4f144448561c170e179b052d87b6c117617db0b93a5225bd6208c9060a8ed93291309890624a62241942678f0568830543c52175ccc44c92e415a215d10fbc85d43111309894704a74241892d3090e7c826243e462f01052d8316c12761e410ef882a442ba21ddb05ed87f6c2f36085b0f2d8211c15f60a670f9382d742eba96310616824a4178615b50410b08c3661315ad5f6074c263d021cf91780888dc14b60c5b05438271db72287d0ce84c2625ca121ea90ad482d743e4e1e5b0fed873e413a1e50984c48232411760cbb055d85e6c10b60a5b066d8776c104e1d270f1d8316c16ba175d770487a0413420ca133c7856d415a214f944b87b8263be21e410616aa6431c130989047987b943bca1fe5060a829150812179b0eed8221c2d8e1d2704e885744cf1e1ea95e04823241976085b04ed878ec3ff615f1250385d43781309890f1482a442b22082904ae87905b7221f9b0faa8216c2b6a1e3b0616877c30813098905cd858ec11761e7b047d87bec2ff608470ae38799d3be208c90664bdfc43c8224b90af8a58c4127e15ad0446afb043af24a0704b77dfc63e461e8104d0832843d42678f054282f6c2bde0bf1042d858b4187615bb0f6387e741646f9911c26825bc2c4a15236ef8824fcc56615911fd2777c6111a5e9ccef8c20043d1209890e94831243d5215a904e882f6c2fb61fdb042d8296c3cb61d5b061d82bec3c8e1ec706138299c16f61f2704aeb9bc414421ef10b78822fc2bde16ad1d6a88f4412361ff30bf982e2c2d023a310424824c41211e6f18f20bd8c5d5e208bf0bf885ab4940ebd8104b77abc63e46162d04f885ad418ea82f1315987a443bea17c30b0c8c64305e31f230e8e82f0c159a5ce30be085f6419b263a30f2c7d3c6131208835bb887f94182ae8f1062487aa5bd6209d17298b26c4e0f5e8f1ffb88561c170e179b052d82e6c3db608bb0bed8c13413a280f1b3c785d43fee3e53164d887904173638a50bcd831ec2af61d190aec6ddc6131283710624b0dc42f6a09a155b885e6c3bb61d270bae878a546e1ab718b1d892e43be20c2d05ae87c9c3cb61fdb51b8c73e42ba1c371ef0882e1b06e3bd710e7cb7ac37ae309890fda85ed41342c5710bcd8749c16ba15a90616823243be22209065d715c613120b9b045d85a1c3c8208c94f6882f047921c9718e7cbc5c312e316f506287c5c778e20b9b0fcd8316c2f36085b052d8776c2b0e1d270ffd87a1c3b8e0abb1780827442ba208f30f7287f942d0a28777d3882644155dfa7184c48c5b41192096f0aa8876a43af2092d04ae822fc126a16ad0ada85ed42dea08833693824fb78e309890f91a08c411e61ee50ef287f94148af2b16f58bd6c43c82e53153d8824fd00e21ddb0bcd822ec2f761efb0f339e71c11920b230bd4be6442d3a08bf0b569b49b00e3098904e8855442d421d510464825bc19761d79042d8771c2a5a32ab0b56822fb4f63cbb104e88cefcf38e0aa10bcd831ec2af61d19066c72ec613121ddb0bcd822ec2f7617fb3ce3823242d0a17a90af785a74117e68ad76d8c88c43ce223d11d1892ab3eb6309890f40b46c414aa1e910ada857443bb6179b045d85a1c2b8e08c93fb0824d3936308830fda82f0410422b56e8d8c7c8d75a20bdb042d82bec14ce0bc32e7182abbbd6309890ac38761c170e179b042d8296c11761ec7061385f6c2e4e08c904e885744f38e1da905e087a442b82095d056687473e56309890624833254962158705c385e6c14b61edb045d8571c2c4e17db0b938c13413a215d10ba885a843c52152d6248692c63d12d9310f20b94c5816209d10ae8875442b22096f049f822343af215237950821242a4a5e9ce058c776c17b61fdb0bcd8216c3cb61efb0bfd8571c2c4e1e67064387b1c3e4e16850af7a8cc4c566db91040e824fc3c62095d7ee8854b4117e16ad0f3888f448e361d65048468cc62b5a9d31050e82575fba2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b7d4c8853444029298fd4cc554c3e1a098d056f931355c8208b10b698b46cb95a15e339f064a6611ba15530ea988534ef5ee51937278b40c15be1ddb05ed85f6c7daeae410bcd8216c14b616d3045d8285c16f61db36c30854ccf3aa1e7d0fe289c6c2b6588998e7c826256632eb190ff2888043bce0be70bf38205c2f36085b052d8556c3bb6153b04ed8316c3d76679d421082cb42cba09d110a69338c2ea21d2906248d1d3d633094504228d03c165a0be12a196cc663e1a8d190596bf464128a67ed222eb2703fa3322015bd0911742fcd9d1984c48a0dc72062e3704646346617c2b1211100824bd2242e519a9e391d9cf96dc5198ed6940cb0a331507058385e6c14b60b9b065382ded923327a16790624662b1a96490ff0827442aa215d10eae829b42f5a6dd56d74a2ba42dea1f9b04ad85e6c10b6155b0abd8561c3d0e1ea75e20876d413b20c59049a6e8679e929f48ed0ce15a42c7d9a198b46af3a3d4331f5d04918d8042b4616fd05de878f3a4331e710b128e7441211a2198f468d9ab84330abb058385f9dff127ddeee0cd2e8c10f19c198ef385f9c102e179b052d8556c2a760c5b0f5d99e7498b9a4198fffa1fa4187d84198fff825142c8a170f057785ab48e35a8198fffa5fa42e1e1cf94ff4ba044ebb2fec1500cc561c2f0e179b0f2d822ec2e764f66cff4c2e6c2f36153b740882a25fe221688dbf4c556c3d4ebc40cbf4c22346cce7d8ad3f4c5f94102adbe8c3f4fd7a4a766abe96df4d7f4c14b60abb3f6f6afa6bfa60a5b0bedb6ba515d2095b0bcd8556c2af615870f53bf7a611babc410fda85ed413b20c557e20737a6746216ad11187d7a611ba1fff05f285f95f5d20b9b04ad85e6c2ab615870f53abba4110625a70fda85ed411d60c5504a2859143fe615bd0b8782bbc123615ad041a87e4c3fc61d3ed774c7ffd8dd21d3f0fff825142c8a170f057785ab5db61c6e9846eaf1059ad1fae9b2798296db5d317db055d8262413a2444b2c6a62ba613a275c72c6a6cba7f9d2d5694974c215c136e17ef5e74823a57051fce98fc7b55a379d3e8e96ab4826243e921649050787da42de6fb290441825149916168934d9a8e25e8521fb50bcd821545e6de8e984c482915aad21f4905a28227c3d3ebb69047987f94182a0a157d948220cff160a5b0bed8cefc13a258d50f48a08a42f360c7b0abd8561c2bb21fb5062a8746376d315530b79beca44b4e08eb057587fcc2c160a2b0b958246c3f160c9b1d18823a439f2c4290ad6859142aded7a10fc9735a63f6a17b5062a965e36ad308837324755a7cad2081538c5795a78ad25e732545715a6182a718ac2b4c23743aa61fff0f2182d0c2e861f430461858cc3c661dd70a7b85b3c3e3e155f043f854f42e7a15d30be9876fcd39608e979548223dc752eba95a34a2aa574d1e6698f7d827ec2f36085b065dbfa4374d39a690521a4ea334d309890b798291439f2c46923b38bc042eba0b5d052d8287417520c5b05438261c170e08c95554822ec3c82179b0eedb474368d308f30f728305417e60a456234c21342b5a23d1111889f447462e2c959d48296c18b60bfb04038331c178e0ce70bc6bbea43c820a550f48877d46de258d4f7d4c2004144216810ea0824242f62fba90b9f85a4c3ce21eef042c82613f7530c350a9687a4c10b25d6cf5d4c220d27520c153fc58296d675317db19df822bb27531cf9202578ea62b0a0be50ff28339413ca8aa948d48220c5e024767052d85d7418b6167b05bd82a1c130e0b87050eaaaa43f6a17b50f20b47442dea15a105ed8216c15f6173968d4c74642db191a984c48bc048ece0a5b0bae82d7418b60a8704c382e1c143aaaa90f20b47443bb6179b045d87becf38e08c90b3c85a742cde173f045685bcd7b01aaa9cf6887a44b1a98aa98bf6be623e55315930b7982515eb12f7290e7c9892c151216891b468776c2fb6179b052d822ece4c27f8b0f778220c2f0a098904a2873e48ecef72931259722c2d12670b1b46878c4dcd61ddb05ed94dac44620a530bcd8216c2a3608bb06139422c18160c490b15832ac2ad68490fb94c2e6c71be0a890b44bd844182aff10e394c2574142a1e5cfd94f0ca4168a1f970adb8213c17ded4c9265982854ab560a5b062d82e1c2d4ec7c0e194f34a410ee1fef0ff0bd1250d820a151c3c956ab9a5308455a94634a610221636fa94c2044141db529c29487f5c13ee0bcf0f4fbd325a991852984c48754dd0520ac50f628215c136e1db706278227c2c9209490fe9823a57052709b0e7cb38a3fc5315ad11e889f4579919e298b5082684592209d0e714d322da8521fe52fe98296c2bb617db049385c9cb1aa09d10f48a08a42f36083b0ac3a88a42fda085504ae856d4d7f6fdd10ba8688a7485261ed0507608a617360ca77a148790578821f8705508556c3ef609d8fa14c2e6c194e4332ea14f10a4128a0a0f5214c56b5f051c429af518b584bfa5f82999559badb705315790ebc9c26cdd6de829c8148325c166e08e95990856b4d4360bf6c814c26243fc2acc90ee8830c414621d170bc08792411d2a7c90f1b8322416760a5b0bed87cdc29f233bed3e4c56b439f222311d18a6f244402d3c8cde4c779c2fce179b052d8561c2d4ebc415b6474f270b920ca7055385a9c2f36085b052d8776c2af6158704ed87a1c52c2e4c904e8857442aee17510b7abcb24e6f25c72c2e4ef1056d9215870ec382e1c2f36085b052d8589c2c0e1e470bed82c1c2e4e2961726485744677e0b5d060e87bd42aee16f539eabcb24e7be1614db64c23743f6a17b5062a856f4106a17030abbbcb2413b20b7b052d85f6c52c216f50ae87cb262c8a16b76964c79c43e62d9c0f164c20043d12777b05848eec43a11bcc984009cab4eef6b4c90b406b32611d24a8ae664c5a2c5f6e098afa64c23a4f8d5b4c999acb5b03a993e649040a9ea2bc9931d530b9385f9de7422960fc64c27cc3be65172ec64ef105f4923302f464c754cfb02a0c8e464c55b4129d88c9e864855b410da) (ReplayFast.packedGroup 6 0xc5f98fffb144415ddf9f98f4487ffc1992084978fc82bbc3c4ae8f955087c7e7a3f2a2490544747e62a76173b0bcd8796c17360ca70bbdaf1059e41def9e17cacbe59df20811520c73be6128a08110446a984439f296f98ae88274575f216890544bfc446d19baf98a9d85cec2f361e5b05cd8329c2f0ebc414a886cbe7ff120abb052d8316c9f5aa7e8e17cc751519f20a150b7285794102ac219052d8316c9f658cf98408873e4bfa657df052d85f9cf965a4f99d18ae1e389f31fff7fac8277bf1f31dc513656e3e62b269f78ec7cc2fdc17c29038f47cc79456091a8f984388f90b91f32261487c8253d558208835ca4643e61486aac0f07cf70e419d61dd9060585f2c3d71bf798eec8a033bef3439b273d67de7e0f20ba1643ca5de43bde0bef7faca61e4103d9779840085bcdb6f20a810527bfd6530f21e4eedbcc7d75e6f20a3d046fbfd6530f20bdef9bcc7d7586f2083d0eafbfd6530f215dee1bcc7f85047295794ebcab5e4173d9d79ffac82b7d5af3098d29dd735e610021f017aec7d5e610020c817fac831db2af309594cbc8595c2b3e0be104c18583c3b5a6a7accbcffd643aae0c7705f089e84121e0b9b062d829142f360a5b0e7d8541c29f617e764e08223411a28e79729c739e62a46e0b8c73cc5a0c4b4e08eb067582bac2dd61eeb0ff98302c2c161e0b0a8585a2c16960a2b0b9587fac3d361d9b0fc58326c1856090b1d18ae1e42dbee4794a3c82ebc3fb215230ad1824bc1986fd391fcd85ce328f3a3390497791e63af20ba5063282ebdb272092edc3cc5ab487360b08cc3cc5634835a2f7164e0721e62c9eff592b8d7c1e740f2164f7fac8253c2b1aa820d03cc2005df720a810527bfd652c921e4ecfdcd3f4c2aa5efb9de1ca08e5f772159f0b798260d0f72c5190b1782a34e0fe0b9ec3dcf36242c1dfbb98b79bfd642bbe1d57063b82f7c103e9d39505c82ebc108a09590aa98548d5d72090f66c4b3d24110625a7383f8fb5d2e9208eb067582bac15be1f0d0ff98302c2c161feb0be58766c2b960c9b0ad1877643d8616d30e92add246aea1eb90b6f82c6414a209d90668855ec1322179b349690ed35d731553765c8220c190625a7047582bac3fe6160b0b9587fac3f160c9b1d18b8ae415be088d655cc568c3d8616d30e9287d942b8a529cf15cc2634b3fe57673a59bae6414b61e9169d08e2d3d973b321611cb570440ee36a169d08768c963a1feb040d8286c3fe60c0b0f0587d2c3d960bcb047587c6c3f56099b0455b82e5c3120adef05ced2859541a0b9845ca8c0544720a4504ac82234125eb309044185a0c4b4e6fdf0475833ac15d616eb052d87fcc1816160b0f0582c1c2fce0b4b051585cac3d361d9b0fc58326c18563a31519cff4e43ecaf9495d1c7f4e62b4aa1891879977333a731d7905d2831943cca0baf5180824bd4472a939729cc56b56641a539840087fa41682d8610ede82863b27317270bf3a1a857471a9398aa98220c4b4e6fdf0475833ac15d616eb052d87fcc1816160b0f0585c9c2fce0b4b05158246c3d361d9b064d830ad74721db3435085b4c2dbed3a114336e8e62aa61d531aa1854cc3e4a1d330bb7b8f042da5b2398aa98a19c2da6171d45cc688e737b2090ee11ce0185664182398f0abfd643b3dbc398a9ab60e3b87315530f658272c2b961dcb0ff98302c2c161e0b0ff585f2c15d60a9b0ad1ba864493db839f41c82373b07308dd4b24ba0e6162a1715394e8d1e310730a7559747c0e62c320b913bb3740e62a62c020c81cc7d7537b2083d0f678757c3f7e159333f6bfd64110615df5d0c986ccdfbe0a5b055d82c1c144e17274c24ab9230fb315c50fb2877e5431230f2cdecc200527b20a8106748293c3b9e4c337fac8793b27b3a8d976ec878542c9e687f261982e7c2b3e0a8d37197b7676bb20c970f2b930cdebb3ff590eab6d76611ba85d90ef4bfd64129e158d113061767d3b299d92619bfd65460199d9ffacbd123d3b30a75796cb7f0411066fdf052d85f6c1576087b0a7d85bec2bf60b070b338559c2fce084d4bd0821159e9225a72691b75642f8a0991047598524144a49d5344887fcdc5b21e310ff4828ac14ca0804f96cc2374162a17157facac503c5b3dfc126198220cdfbe9749052d85f6c1576087b0a7d857ec160e09270ab3bfd6418ee092f6eac85a94154a168336b7935b43b3a323f71a46a36611ba1d530f5e826f42cc60963041b87bdc3ebe09d305e9ae923feb3153540ac6fd66d122d949052d82bec16f6085b066c82f6c3a0e0cd10fdc85853ceb3168b2a2eb33238eb3084b79508542c2d363778edacc23ac15d61ff30b0587fac1936377927fd6cd6746b21552e9acdb4443b8a9bc0f1acc30e42db1a3598ad287714b03a16d2feacc8804f0f6bf98eeacc26242c2a17c5046482d45a2b20cd10b48878e5ac2223790aec69566bffe37f90f7598c74ef65b95984c694f1cf77623973e5b6a566131215d118b6858a53a31b1598fc29a28ba2b341234f706456618b627a14ec46856618b627a125676056610021f5d0fff85bcc1306ca89067482ba42dd21ee904f48225c152e09370e9b85e3c3f1e0a4f0ba78233c159e16cf0ae78773c2fba08e9512c877dc148a1dad32e968966b77208457fa46096647a20b090e8485cc45b099c59c1ccbf663d8b3157b0e7d8319ce7461d38fa2cc262411baed890a888744416221f170ecb8265c128a0be106688776c17b617db0bcd8216c14b61efb065382bec16f67412e02cc2d442f52f34906686fe663dca1de50ef9888043bce0be70bf3b8e842f36085b052d855ec39f60c6704fd8316cda5dbb998400a4f04bac61680f5ccc73e44f424ee775d062e662aa60ceb05758302c2c161d9b064d8c4c42da583998f5699abbfb330c770eab8243c3bbe0a7704a78767c2fbe0c1f05ab8207c3ed288990abc875e416f21d6505d2831943cca0baf049782f84128a99490596a2324bc6e0a53289a888c41236151b0ff98302c2c961fcb05b587c6c2b360a4b0ba5858ac2ad6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b0b5387aed2f4a090f4e2c8f5f42d120a890641b2c856f4271a1131a65e97bb4a098d056fb6d6440eed5c127fdb1d64c20e1feb040d8286c3fe60c0b0f0587d2c3d960bcb0f8d87eac133608ab673cb9883bb4b088360a2b24642eddada5fad28243c128ad2a4fad2f4a942c8a176f60a2acc842d5a098d056fb5705ceb24ffb63ac990ccc20e1feb040d8286c3fe60c0b0f058592c15561dab0f8d8566c2bd6099b0455a8625a6b2b3590fb263a962d12a20505446da97d14ab8a50522a4a9415be08e90e7c9d2cdd73227a169d095b9d6642220160a2b08142c8a176ee952cd81571f192a58474873e5294a088360a285dbc2c8ac20511008779c2fce179b052d855ec18b616a7648c652976642d3a11ae189e8584727eab3ec56e29612b2d8a5efe2a62961172b724f452ec2942fca1f6960128243be14b0c1360246c297030a090f04a2b081417c21cf97b948b2e4d755bf25846e87ffc162a17150ff78297c3cbef7258474ac5036e4bffc55412a6c954b8a709b0ac6acd1414ea9e250b79bac93364b089f52e27ac97344a964904c48754c198a0ac50b6287b142c9209490ee99c26c11d2158d0e7c97f4c14b616db0aed85f6c13a215d105288223492e6f924d292c7ed5f80a25010ac37e4962a4617510f408328415420c516892832142ade16256e12744962ff61ffb060385e6c10b61e5b762c82a9d7882fa48cf12c26243aa60be50bf287f942c8a8185044f825243fa6156f384d856342de616255512a68967462088d24b96a896111a49730a91bb095b84a0a5104e88776c2fb6179b052d8329d78829e84ee12e5415c1f225a6f612c2e6c3f36095b0bcd8216c2ab61ddb0ac38749c13b61e270f538274416babc410ba8bf7442f69a82584c48754c3eda08ed047485635f28addc504ae680962fcac025840aba705f389ffc58f4f87afd4b89dfc58522a7f176f8a1fef052fa6b043fc208e95c1c6df17f78a1e9f0f5f879bc2ef21fe16de2a0613f78bb9c50ff0acf13b78b17e51560baf1615760a5b65e2c316c2d4ebc4127ef6cf1613121d5356e287db411dab01176e2ab185f28addc58e93a77164dbebc40f6e2c5634ad15adc5c0c285f94102a2ac1055d8296c2b1a5fd2f2e2c764d7731a5c58474a06138b8b4e7b0e9889213f38b0a152ad56e71613121d530fa482b143d8a089f0b24825243ba61fd304d785de4e13608e90ac685bcd998a156f5662ae0a4145ec6c55e208329c3d4e179b0aad8776c12b62d02e362f8b1417361f9b4c2485e6c10b61fe504138749c3c4e0b5d0bae87675858a1d1cf162cb40c76c29e84e162c23741736095b0bcd8556c2b0e1ea73c996b317d18ab344e662c7c8c2c8aa0c905cc8296c2fb615fb0ab3831e41646a06139bcbf0144a02157af462e5fa44b4ef0c51b9d82babe18b25a70641823ac19d60aeb0b7587fcc1816160b0f05828ac2e561e9b0465874ac3b361f8b064d830ad4e8ae745d0c4b11134e8b1e890aa98764d378215a545a2827e43df287d910809688b168b0b0523f687413668be8e90b0f74d1613121d530fb6823b414be16bf04df87b7c2b0625a7047582bac3dd61ff30b058542c2d161f8b064d8242c746299457ca2c7f842b1a1cf978a266516165a17ad0a9f879c59f0adf78f8a2f1ca43a4e17270bcd8296c17369e84e0a2c56b5ac898145b6b1b0083fc8b1e890aa9884042b8a16d318c4821243bb20a73055487ae3ac8b08010f448969c11d60aeb0b7587bac3fe6160b0f058542c2d16172b04b58246c3f161e6b04858e8c5a88a0a710f38821c42d020b8d0424824c49cf617415a22b41143ec9b4458f0287e4ba88b1e890484b11143c4a3642e222c554c4b4e08eb057587fcc2c16172b048d8326c420239a70b696c116859a0908e822c5f241499904585138249c2e4e17e704e8857444402c9850624858a45c6ee8c8e7c2c7a242aa61f3156c2824242d161e8b04c587fcc1816160b05c587d2c2a56162b0655855ac13361f2b73e0a76142b4a09250f12b6e242da608495720857b4480d9d85c9e08cb1470cdad858aa987cc41212d2190b458262c3b8a1ff30b0585b4c3e561de34cc26e616472e2d9748c2666162c4ad2191080ba923930b09890464822943b5289190b0a64616dfbe0a5b0bed82aed52b181858ac6873e43fc2b569774267a176d0a08dcf742c23743fc23281052d8316d6d0b0b7b05c385a9df481e685846e87ffc2c8215e90ef485a5c166e0c4f0fa78333c139e17cf0ec087e04167a08bd55828220c108a09897fac8969c129e08eb057587fcc2c16168b0fc5b1c14165a156d053685eb417ee0b4f2e3582e842b1a08e90e7c85b642af61d7b05bd87dec2f36085b052d8556c117616870ef38321c2fb617270fc38880413a215d1049a876d43eaa16f50ac88c9843ab9c7058ac6ae81417ca17e52b8d8aefc6f4216d8d582f4414108a16f37fac8253d120ac9050ac6ae8142c8a0b8f0446af416c20ec75927fd8206c14360c0b0f058266c11564e1b3459654172e421feb040d8286c3fe60c0b0f0587b2c133608ab270d96f8b920bf5c159026241617ee09450ac6ae813a20b0b2d430285bcdfeb227d111e88253c2ada17ad05fb82d3d9bd222310474b832570f20ba10e7cb4b24171ec6058b228ec9b0c0b578f7facb2323740bca05060a877cc13e6ff597e1072817a40a08e936d9a7de3640bc3290aa77481611d21cf9647c7881629fa15bcd102d56041311c205853b873e571f1fc058ae88274470167a1b4a887b0163ffe08096f7c87c343d1a0c3f795085f842ed24ffb0ff58206c3fe60c0b04cda37e43a8a09890fff873e4148693f90577b6fe58ff208c94ffc854ece392179b0ef39f2cb3ff316890544a8e2416e21f714bfc9f2cd3832e7f8cbfcfae24be31e7f98ef385e6c5e6dc7f98f5d9a3b42ab608173e5976fe613121fff0624833249daa7cb33ec2874fd5c827514c9fce8565a3f20a5b0b4482a242fb60abb0bf389bfc2ee27cb3234097c631bf309897408873e5f3f2c5f95324b47e4b6d9) (ReplayFast.packedGroup 6 0xb8b3c4e8db04163a1f1d2216874fb766b0a2b0f4d8201411661e310b76854a3166b1f5d0aa985b4c3c461de351aa878f419d60aeb06058582c3b361f8b39f08db035a6b098969ea8776c17b617db0bcd8216c14b6175b045d87bec194e1de70ead82bec16f6bc41609a82d443aa208c90f20bc0e42c321db90b6c704d63eba08dd0aa98754de86ae2350b6ca2d543cf21619057e8208c3a4609030f20854cc3b420a210e9985ec546aa1e3d067582bac1816160b0465874ac1936099979ea788d611ba17590fcc85e642b7a1e4104aa825042d220c210f18856b523a9f4358400823744b4e08eb067582bac3dd61ff306058582c2a16168b05158232c3a560c9b0485bdf542eb21f990bcc856f43c82095504a085a44184216810f18829c41212e5c50b047df5611ba15530ea985b6516aa1e790b0c8748c12061e410a998768414421d330bd88cb15e7ab16d30ef187c13a7abf9d57f6a822ec19760abb0bcd8216c14b6157b0e7d827ec2d4ebc4172ea833442d221e410bcca8b53cbab1d510fa8879042c3281d4fceac264419a21d510f20825042b5a1f3148ea85a0c4b4e3791601064756f53623d114a2829c4121181d59e0085b63fdab09890fff823243a520b51066887c442d221e41051085e6512aac2d5129185ab43a7e0c350f78876842eb61f5b046d85e6c10b60a5b0abd82a9c2bf6bc41516af8d6410f1c2d58fae8554c3aa683556baa82d4c3a661ec357aa85a8c10460a230f3c878f43df609fb0afd876f42f36085b052d820ec110e158704138759c154e0be70bd3a2d541362151d0471af1042a660a350f81931e43e26c988d7aac7a243fd65fcd0ff9877b46c89d7558fae8554c3e4616d30ed98788d46aa1e3d057ea2d5414b615fb0ab3bc04316ab08dd05bd85a9d788215bd0f0c85b6346ab16c3345985a8b06ab15530fff823ac19d60aeb0ff98302c2c160c4b0ecd87e2c6d8215310fe4877b42da61e230ef1bc29414e61d3f058e830d43de2aa54c4aac554c3ffe25a70651823ac19d60aeb0ff98302c2c160c4b0465874ac3b361f8b064d8cb146d8215310fe4877b42da61de37852829cc3e0a1d3f058e85ec4186aaa55e02c876844fb2087af92ac26242aa61d530fff96cd5ac2a0a5b0bed82aec10f616fb0afd82c1c2cce15670bf39fb7d5f2a0aef6cca8969c194608eb067582bac3fe60c0b0b0587a6c3b360c9b572085b4c3b661de37852854cc9a7a0a730e9f832cc3dca0b1d602ca14541191af9584c48754c3e4a0b9961ca87b4de72a0b51046485f150a2a7d1d39d1859cc2af6179b0efd85fec2df24a06f9cac754c19a21e796560879cc2c72e8c8e1cac262411ba1d530f91854cc9a7a1fc50659a1454b9c608c90f2082d45b22a16f10f3c855ec1646179b04819a6a3b32b1e8904c48554c3ffe80957d4a823ac19d60aeb0ff98302c2c161e9b0ecd87e2d5c8216d30ed98788c3bc673e17852829cc9a7a08490e9f82c743dca0cc9602c82323f52b09890faeb0a5411928515798a8330c3b7a1e3d051185f8c2d460c1b14a885e4b852b08dd0ea987c8c154a0b516c8a833442af61d7b0fbd85a442f36085b0aad87904194e0c8704d387e1c2f32bc410f3c821e42c7216150f39854cc16461d33049e8240c98f268b340d06025613121f5d0fff87c6c193625230ff98582c2d5a1feb0575874fd862a16a304118288c3c7a1dbd798a82324154a0b510f3c83345162b17992fce7cc563aa61f230be2a1454fa3a0cb305e170c5613121f5d0f918330c2d861e3d057ea145411920aa505a8b016419a2099d0b4882c8db3221e40c28ac5f1413225ce3325176456154a0b51066885a4497467d6ec48ac7ffc2e1e09452c3585da414b60abb410aa88543a7ed6155b0a82bbc3fc6e6150f8d87fcc12361792db0af47e51d49d61584adadfa53091e6158aa987f8d642a16d378528566c3b361ff3060582d2c1456091b0415bbe23642b17930a8d8302c1336ae40d10add7657882b6e4c10ac7ffc110625a75b72823ac15d616eb0e9fa30563fe6160b0f0582d2c1456091b064d830addf1184158fffb6053f02b1fff4c0ab60562b1a1d1ecc0ac7ffd8eca158d0adf87b5c13ae1777046782c7c2cbe1e8d0b79830fd1eca08450aa987ffddeca08830ac18969c11d60ceb057585bac3dd61cf90ff98302c2c161e0b0a858742c1616168b05a5828ac2e5617ab0ff58246c3d3617cb05358766c3f1615cb06158242db5ca170f0bb4825155c8216d352f2a86258dca0aeed2f2c20043d121fff0f1185cbc3bb2c6e505778778de14a0a7339f0874fc6d8215c50fb287b242d920ac95b72831bc78721eb90b40855842c1a7b9d05ca85b036dcb586b5b24a612414b60abb27b371b963ffed1f9054482bc53f11dae5840087a242aa61fff1d18bcd9418ded4e50fb2857143b8a08490b698788c193a41e10ef18764c61e6b1595e8085a05e4821d410ffc753962aa61fff50c482bbc2c8aa0c905cc8276414b6157b0bf385e6c3bf617fb0b7c9481c3dc6a0e5104d85b4b41cb1d530fff874cc2a661f93064985ab43a7def65d98487ffdd80a170ec7b2c7c6c19361ff30b0587fac15d625a727fd71d963ffe158d05df7ed963bc673e0ddb2efd842da5db65ffc482aec2d760a5b0f2d85a9db191f3658aa98548d9571d365d6b2aa0943dbde365de20a7a143f6a0be56f6082554c2d9dd658b44854ed3b8ab648d6b2c26243aa6bc65056287b1412921fd362b28307b4acb15837f147159612b216f37d32826bc2ef2d8a50507bd4a43ed209454332b05942b1accc50ab7a85962f0ac510e0b2c23741106158d41249722c2d12a3890fdab4e241736095b0bcd8556c2af61ea70aec9cde5c4098665cd0c8587bf4cb08b95b928283c3ed20a0f7a94825142b1a1cf92fe98296c2bb617db0ae88274575f280f105446f1962de6b6a50f868563598c9ac65cc52a7f1398cb09590422823a55b4a1ee50ef287f94182a0bf30ef9888043bce0be70bf38205c2f36085b052d8556c2a76157b0e7d8319c13f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eeedde6c220c4b4e08eb067582bac3dd61ff306058582c2a161feb0be58766c2b960c9b0485ad7342cdeb1cd41248296c2d120a8905c3b4e236b9b08010aa98548c3bb215a30f6185b4c3a4ab7491e1c85cfc2d02a01904a085ed53c521e40d8e6c5f6c1576304cc8e6c5615839a09450447707362c8a1eef60a2af4137d9b0b991e4077b363aa61fff4b66828cc146e15f70bdf8563411d2be88cb66c7ffde0eacacd05a287e5c18ae15b70bc7877bc3a3ea02540c272b363eba1fff4166828f42c7a1fd7061b827ddff8a0bbec166c7d743ffef4cd041e830f42bae0bd70e7ba6c942b7df4cd8b7987ffc39f2d70d0ebc82de4174a0c650f32a833413ae1f77058f85cbc18decc75052d85f6c15767edf3bd791bc3419b09896d46a0d342a221d11058882d243b2e09970b68b568411d21ddb05ed85f6c3fb6179b042d8296c3cb61efb06538799c15f60b872d9a87c9d788217b50fda8339413cae18d5e3a82d73069bde8d047482625ec821dd10618874dc3f6e15810bc0829243c920cb70f9b879ddc0ead5a10f1bae934b66a0a5b0bed853ec2df60b0705138249c2e4e296104e882d742dda084d0ea99b7543a3a15ad0b0a85acce29273d50e9c87b343fd21f315fc6820142c9a0a2b722682e33749b1d530672827951f1a09d10426856b43e62a44d052d8289c124e172714b082d742dda1d1d0f69876743d9abf8d0aa685934172a1d9505c6b0085c89b1ff30b356913611ba0a8705c385a9d78821fb5044a87d54127a14fd05bea2d543b721d39057d8216c164e175d0b76855357f1b096b0ab587fcc181608eb0a8d8a69b1f1b1ddb05ed85f6c3fb6179b042d8296c3cb61efb0b438329c3cce1de7057d8321c184e0b7b05c387c9d78821fb50bda85d7416ba08950b7682c75eb1aad8d042687d535b1b08dd0a7e82df43e71f58d846eaf1d5c31a0c390b6c87e642b7a09350ede85954886a1d330ad687cc42a9a096b0ff9823ac851225a7168d7863611ba0c790bac87e643a720b7d0ade77a3613121d530edb8592412921dd30fe9826bc145ecc7504748296d8d8a17db5e2091dcc5a05da8d853aa2a3414ae1db70fc7a4ba3151b08e904c4ac23510720c310e9b87edc196e1f37703ab5684677e1e370eed85f6c3fb6179b052d8796c194e0b870f93af1042eba1fb57cfab34a42dda089534568969c3e62154d38f4823ab611b09890a888744416221d9704cb8cefc3bb60bdb0bed85e6c10b60a5b0f7d8329c15f60b7b300775c3613121fff5b06854443a220b1105a48275c13020b81608685f943fca09e5748685b4411ba1ddb05ed85f6c3fb6179b042d8296c3cb616870653829ec15f60b7b05c387c9d7882175d0fda85ed5f3ea0c55057a824d42e72170368d47a4362da20bdb0fed8216c3cb60afb053387c9c2eba654904cb70437bc1aa6f5052d85f6c2da1de0d8b688776c2fb6179b052d8329d1ceadcf4db06c7ffda8eafdf50bbb87ddc119e0b1f0b2fb31d414b617db055dadfd5e41a084543f47c8363ffe0c3f510685c3dff1296f8d106c7ffc148a7edf6006a4034110625a7047582bac2dd61ff30b058782c16960a2b0b95825ac12361e9b0fc58326c18561e6b0ad6bbe24171ae7450577a9494112a591cc806c7ffd5032cd910e9f7003674620b8b0fc58212c3fe6160b0a8587fac15d6169b12d3bf1d36feb1fff0ac285f942c8a0945543a82bbc2e1ea3f512d3823ac15d61ff30b0585cac3d361f8b064d8e8c42b5ae744d1fac7ffd0832a8190e9f7f7d61312c2750ee8830c4146215490e9b87edc2b021781052487925f5ea1e777b7a8561553e9f9f5846eb932414b60b870b53b35a353ebcd2912d3823ac15d6164504a287fcc2c1616b70f1b85a2c12361f8b0f98856b4746209090fc9878158889f6f58474a9bd414b617db19df87cdb4deb0b7b05c385a9dfbd1faf5853a823a505ea22010ef382f9c2f36085b066d8776c13b615d104e883145ab421750c17ac211539ea088d773a773d77882c174ce7ac20043d1208830ac18320c2d0625a70475833ac15d616eb0ff98302c2c161e0b0b4582d2c1456172b048d87a6c119617cb0e958766c3f1615cb064d830adf6ea09450b22878dc2d6e3a3150c4b11143eca1d930ae2bf91410928b450438827e4b539fb758aa98754d6aea8e75052d85b6c2bb617db0b9385f9c52c215d104e882d743fda0c510ba8854cdc0ea1db3054e878dc2da615770b568a19b6aeb155360ba8296c2bb617db05838289c2e4e296104e882d74dbaa1d1d0ba882c742c2a1d330f92828942da6c6a10b5b705d611ba0a8705c38cc0c3f6a14fd0faa7b9d6fd56fa753ec5878db1ceb08dd05bd82e1c2d4ebc410bda87ed413b216557e207e9d6191229390a9d874ec1676179b042d8296c3db60adb0bed8314413a2e0750ba8709d718eaa0257b207f1d6111a9fb8de3ac23743aa61f230eb98240c1645cc75862da61d318eb09b70fc785fbda6c9d4758fff8745c10ae1ed7441ca80949436b1890441bba1330eb0b870b53b8d9350eb1fff69b282c7d4831f0758fff87c3540ea158d0fbb781d6128add64d03ac7ffc2b26f8150abc875e416f21d6505b282e9418ca1e6563b2a10542b1a15bf0f6b8275c2eee08cf058f8597c18de172f0f46830fd122a080904c487d7411ba15530fffbc9542fca1fe50672827942c8a0aef569a82e6c3f360c5b04ad85e6c10b60a5b0aad8776c1376157b0e7d878ec3f7609fb0ee382e9c12ce0917055d85f9c3d4ebc41515a83344132208c90e94a2ad44b4ea2d50fcca5ad42b7a0b530f61abd543b7a49d6cb5ac23743f3215bd0edeaead42b5a2522dd5ac554c3e4616d30ed982c8c2b5a576ec55ac23ac15d61ff30b058312c3f164f22d15ac262414a20b510ea887d44119215f10664a075411ba15530ff4878642b7a0afd779aac2d44b4e0ca3067582bac1816160b0ecd87e2c193636c17db285b4b616b1f5d0fffa2cd4193625230b0585ab415d61d3f0f1ea968546a9ef358ea987ffc3a661ec30a99aecd43fe6) (ReplayFast.packedGroup 6 0x15bf0f87b7b34165a17ad059f85bcc148a08e9532ed00d411061f310ac6b89742dde1fe30f3887e4c1236171b0ff98542c17161d8b1ccb789761312a0c9428c8296c2fb60abb4822771763ffe08097c2ead1743c860abf724e856fb68bb1fff742e8595c176e1def0b2f8557d1b39f85d8fff87afc10fee49d05df7a1763aa61fff7fcea3e742c661dd70a7b87c7c3b7e156d5c4e85bcda139ff9d8ea987ffc106608370f7b85a7d1b3a17bec7cec7ffdcf3adecd0ab682c7d0f39e79d856b875dc2a3ee89cc3cec7ffdbd9a0b2d0ab6831b42eee1d1f0e9f85bcde73b1fff0b97823e55b3adb650fff8cefc187e0845664e8969dc192721b4b166b6763bb69dc51f6b636774b3a156d524ead275bd9a0c5f7c4e696762aa60a8f05878283c3c1e160f0f8b878ddbd9a16f3059685eb5119217f7047c823a42b1a8bed04418969c11d60ceb057585bac3fe60c0b0b058782c16960a2b048d85f2c2b960c9b061587765593a3ed70ae88ee9413a2099105288c35cf38e1ff70bcd855ec13b215d9058c87fa46aea0cb90b69876947e4dac9d8ac2bbe23993b08eb0575a30542dd5b49d84c485d243e2ee49d8ab6b7b33493b1557043b8337db139f89d84dfba273713bc6496d0c762777e4a156d0f077a2763ffe0b776496832fb113b0b2d63167c276148adf1cd84ec20443c6dd09d8446b44b3213b1fff04ef8767c3bbe1edf053b85f7dbcd9df1d8b79bfd6447a227d1660eadc742fbefd6cdb8ec23743aa69d1d0f5e8598c12c60a330ff0823a42b1a1cf96f6685eb4117ecde96964857bc2c8abd8104b79281c3ff60807042d8296c3f36b1ccce8ee14743fdebf250bd68217d9bd2e0c90ff0823a439f2d2c9630282dbb0a3bad650bd6826242aa61d530e7c87f8411d2158d73f682b142d8a1ec504a487f4c123ecde9289a8294c12361ff30f65823ac3e36159b6964855bc2c8aa0c9052d85f6c2bf6156704e882945783a09af710e898843d46b7490b6987b0c145e33bf0b0f78877843a1dd91198708762aa616d30561916b3783b0b99063c8754540c23379187c730763ffe17bf058f8797d89f21cf90ff0b007441e222311d18b8b25a03a1e890fff8591415de1f316cb6aa3e41211d01dd00eb2f1414b6f7ecd00ec7ffd1fd9c01d8fff85f94fdbe0abb052d85a9c6556bc4137ef831bb1fdbbd8106377dfb63ffea21927fd830fb2fdb17d748d679fb62de60a4511e889f4444623a31716482e8439f23b2721758294b17db09590e7c87f8501da9ded0ff2888042fce56e7052dbf8054c922876cef6e07b43fee0845289a8294c12361ff3047587c6c2b361f5d0aa98548dfc02b7490f5185fdc2da60ac319df878f42fb60afd05f18775414b68b55058c8cc2303db0801046e8554c3aa6705d68a4af105730a1585067285915dc8227d111188294c67222523048d8546c3a361ff306058582c16d6159b052585d2c2c561f2b6476bf8042f4a46fb2c5f82955e14a1e8104a087a4414b616d30b4085744130e0b870e9992dac3bb61db50a9982c742f3609350e918740c4785c8ed84008554dfc0246fb04a085a0496d6171d387585b4b01db08010ebc82e9418ca1e650ffb85fdc4fa20a536ad0b4524ef5e091b0a8daf105305a1ff30605ae61414b6152b0b1585915dc820b7b19c89b93c2db20b190bcc87c143c821d7139f67f5b6cd5e1d9f0eef8307c3dbe094f0eabb79b416f21d6505b2831943cca08e95990ae5b449f29c58dcb6dea6db2db1f3105298246c2a36171b0ff98302c2a161fcb0b158762c2ff2080504848c3cc14e2f240ef36eb5959cda1f0d04c6bc6b39cdb0b2d6b3685c7ccd5e081eeb36fb6b42af21d7905bc8759416ca0ba506328799564daf26d2fff8307c2bbed26cf936d7ffc3b3db26dafff831dba4db8fad05f987eb411d25fff3dfd8755c175e092f127c85b7c2a8a9159269f8296c174227a10b7085f6c15761dbb06238251c2e4e0b9b0bcd8221cc0060adf0aa987cc5d5820b090b4587a2c3fe60c0b0fe58566c2c56099b0bfcab90461e6f0a50b6963eb6bffe094f0eaba716411d25fff05d7824bcf5361f312f1b82e8414a677af048d8546c2e36982d0ff98302c2a160a5b05c585d2c2c561d8b05bd8201485d6a538f6d6d7ffc18ee1d9f060f8253c2bbe1d5758d68202411d20a450e7c93c9c440217e7052d8316c4f42d1212b73bc6b7ba5a0aded8d6c93e42de69c58c8d6c26243ffe08410620830442a221d11058882c5c18ae09d705eb830dc146eaf2d0596ac2b58d5a1535335771ab616ae17ad0ab68335c3e2e16f305228294c446227d166f48246c2e361ff30a85854ac3b16a4f905d0823a415a21cf90eed85f6c2f360a5b0f7db12b5a59217973e678caac3b2dc4ad8ebc82e943b2e09972d9a9f33c19ca1797043c87f8c16323866d856c7c35c15a158d05ab782b62a6a098d2aa987d5b015bdf2d0ac6afcb7feb20b56ef96ffd6416ae1fe141666bcb7feb2c62d05ab63cb7f65a1557043b82d7c19be1d9f5f92855b5185a1e0efd96f74b43ba20b1704db875dc29ee1ef7063ba4cb42ada8c2d0b1b64cb7bd9a8d290ac6823a53c92b3210b56825dbba5b09890b799faad4a5a1d49057b829dd185a1e374a96c55b42fc2deccd296c564d725a1edf4616a7163725b8c2d7716bc4b42d7e09bf6496c2c3c2adad364f896f44b4165a2c9ee896e10b57c5a088f0fb485f842b1a91cd64166f8b778cadecd0bf082a3bdc5b09890ba485f5c146e1f170ab685f852d99962d8fff8333c3cbe862ce316c7f85bd99862d8b79b13e4fd56ea2d05229f62bd45b1fff0b87bc8b42fc2f42cf916c7ffc165a0c6d0e9f8294c3b4a08650aa993fed1eca94e1040d85b4c1816099b5fb0630b6148ab308fa16f13e42a6ad42d8fff876fc2f7e0cbf4b668277b085b1fff058f8327c133e8c74cc16c26242fb60abb161b720b6111ef72904ac873e5779a7eab7950b9f352e421feb040d87fcc18161f4b0f6582f2c3e36099b0a9187764108ac511705079f362cdeb1cd052dafb3542ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff59470161c0f360615357abc8260ddc059b03840087a256a060c8105e885f442f6e0a010480831dd5c06dd030b1b855b51a52deccee81c25659a061ff304758969b9a070b0b0b45a22753879b503f281878542de69c7cf281ff80d6206159f56b2aa40c101209590b79829155879a903c4648969c2de60845664e6c40f22068e036a3e6440f8c5a0b2d3ed9829142b0690dcff01eb80c2b3e16f34601b51f3dc0708457b016b80f6c06e602e701c5bcd50058e038b79bc1f3ec0716f3647e6d80e13121749054ba5fb3cc0716f30fffb480c3ba217b70ebb85ddc29eeff59063b856352a5aedfd0522858dba40709890fffbd00c14821d490e8b874dc3eee0af77fac829dd2a5a1e374601c291591f9f4038ea987ffd700616330edfbfd643bbe158d0422bb7f37007c8030ba78297dfeb2a803f83eb21f390071fff75febb7f42b0abffd05278233dfeb21e4f4a96829143bedbffdf3febdff43cae4d9b0eaba54b4148a1716fbfef5ff5feb2909cebfec54d5e0fad47cf3fec7ffc2f7e1e5f627c854d577fbf07d0b8787f851f39ebfd8fff87c356312fdfd71feb13e43d1a962d061f78ff62b1a098d7faca3cb415bdfdfd8fff8233dfeb2158d0f277b7f63ffe85fd58fe824dc149e08cf0b67bfd643c9e952d783e877db0bfb08010fff82c043cae1ed70eebbfd65e0facd7978fee54b42e2db1fdc8fe85edd91f991fd840087a243ffec4fd059697ffde1fac8fd05e885f44106209b70bbb853dc3dee0a010480a78f411d2156d04bb858dca26a0a5322838246c2a360b1b05d087fcc18161e0b05b5823ac3e36159b0ab587c2c12c21f5d6a7e822dc3ef23b273236878f417c625deea7ec554c2a46b7491fcf87a8b89fb1fff647e826dc2eee14f70f7bbfd65265af0fce47ec564da1f988fd8a9aa2273e1fb15937abcb43f63ffeab7d0f0a87edc2fde0c5f0b2f8557c3ebe08e97bbe854d43d5a0c8d2de67ddf62b3e952d0ac6a78f42c1e1f9f0b568256439f21fe17b20a67742c8a80c8d5bec23743aa61fff7faca71f5fcfa0cbd0ba18230c2c661e33057b876fc3bbe8d7d0ff08223c128adc5cc6bec7f8411d2158d0e7cbe5f42e7e17ad6d0c822351859f97d8b56b37a5a5921eef3693858fde2fabd810b377c5f744321f2505cc8296c18f20c5b0f7d8d7c4cdf5fe7d8fffab9f414ee09df0f6fad1f35cfb1fff6b3e87ddc197ef07d4a3e759f61312bc7d6a3e828c42c621d490afb873e43fc2decd059685eb42aeecde97964b4b242d6ea27d5ec0832db44fb0b99379185fed52921ffade3efc1f590fa947cce3ec7ffc10ee1e5f05af8767de0faa49cda3efc1f5fb31d47d8ff0a367328fb1fff0ff0b7b35ff3a8d9d059682c7c2e1e09450636bce743a7dc87d84dfb9e743dbdf07d840087ffc10120a4568de82b5c2e9e0a5f065f82afc137e1edf69b282cb42f5a153f52b2acef44fa20a5311e8b37a44462a4f9048d87fcc3f96d2c91879b7cf43e62f2410f10b6703677b088306418969da68a0ceb0575b171419de0c0b0b0582e842c8a08cb0be58572dcbba08e90ac6873e541920a5b0bed8274414a21dd974dea7f0410dde9bd85cc827642af6179b05cd8b40c165dd1bd8fae8554c3ffe84bd061e8250c2a8615d7044f8757c3f7e0add0aee856fc2bbea2bd0ac1ab194165a17ad059fa2af474620b8b795e87fcc2c8a091b305685bbb157b92bd795ec23a439f21fe1532e64af62c8a54ad0b7768af66872a3a10ff58306c3fe6160b0bf982e2c13165dcb563282cb42f5a75bb2c1a82e842c8a1cf948ae612f610021f5d0fffaccf415d209e9044b8293c119e1e4f605e8e8c417161ff3051597473817bc62d059685eb57e7b1d4f6f9ec7a242aa65d1d0f98828ac2c56092b0ff98302c2a160b8b0f8d87a2c2a361d6b048487e4c18e215e30ee6821242da615ed0b266ccf63ffede3d0bdf87b5c163e1e5f04ef82565027a168312d3823ac15d616eb0f7587fcc2c161e0b0a8585a2c1456172b048d87e2c19360c2b04858e8c5827a0ba16f6682cb439f2a13d0b22b137415dda13dd9aeb4773827b15ad58ac604f7e13a0b2d0ff0b50b3bc7b0959571e678f62f5a9e496f666b8f61002ac3d042b8795c106e0c010f008755c11d2158d0e7c87f85ec820b2d0bd68235de47acc9d12d38ec9be47b1645761e82e5c3e620b1b0b8d879c43c16150b0f858762d387b096139367b0f62c8a70acd61ec23743aa6f83d0f5e828cc2fbe08e90ac687f857d120b2d73ae7e0f611d2e9dd781e8767d7e4a17ad0596a2d7410bdf03dd6b282cb5e13a975d04418320d828a08eb067582bac2dd61eeb0ff98302c2c161e0b0a8585a2c1456172b048d8232c2f961f8b0ae58326c1856090b1d18a2f7439f2d3dcc5eec59142ede17ad686e74f7733ba176f52ee82e85cbbad5dd05d782e6413b2157b0bcd877ec2ff616f9290387b8c3f25d5dd8aa9be3e57ef1e5ddd7a4820034bbb0801273d874243a6217311ebc972b333bb1fe168ee7a7763fde0c1f421685eb4165a8b5d048f747762aa61fff486ebc2752eba0883064185a0c11d60ceb057585bac3dd61ff306058582c3c16150b0b45828ac2e561feb048d87a6c119617cb05358766c3f1615cb064d830ac12163a31646eac56589ba0aef50648296da9ba0c6f7c7c877642da631891aba874949c7dd4dd8fffa8864187e088d6d727137610021e896222856943c4a3ca7042482d05a071c8dd8bd685635828ae25d686ef327411dd90dd840087d74122a1d150b00874043e621e4d04b5855ac3fe60c0b05c585c2c3d163a3128fe65d764b4ef09cf3aec7ffc106e1ef70b4f87d7c2f7e0a8f0bd6822fc2de60a4545aefc275e6bbcc9d12d36cd763ffe1fa951ae823a42f7da35d8fffbf57411d20cbefeaec7ffdbd9a0b2d56ae823a4163dad5d8fffbd57411d21776faaec7ffd2aba08e90e8f655763ffe08e90f6b8597c2e1e16f358ae82bbc170af09d622285894fdbeebc506376c576fdbe219d5064645762aa61fff0f2182b4c2bae08f7044f82afc3f7e) (ReplayFast.packedGroup 6 0xf35d0b22855bdedc7d96d412c6db8f5b3ad615168165b8e2ada0c1f04c1bf5b38dc7b2637faca6b8d5d068e03054766b8e2af21d7905bc8759416ca0ba50632879959ac60a6d0bd6bd38c11d20a8f0ffb85fdc2b1aece38ff09c175a292bc417bb17d38e11d2158d0ff0be38c3f7e0a6f059fa4af551c5f8e3ec71ac18c117dd8e3c871aa38d60c61faed471dc174472e2d9768a48880578829184c871c591572da088312d3833ac181608cb0e95b2d8ce0bad1497bb1b32743a5df763846eacd8cef5e16190f0cac7348df61e410ade8296c146a0a8705c387d543b69cb638b5787ebdf4c677b2d9b1c2374ef5eb1cd052d82dec130e0b870b6c87e642f3215bd0f20825547acdcd6384878577c2fbe0baf0497bf5b411d20ca30ac985a0c4b4e08eb067582bac2dd61eeb0ff98302c2c161e0b0a8585a2c16960a2b04b58246c11961d2b0fc58326c18561e6b0485a97741742ba630ff28591572b2176f056faa98df4c71fe34ec26e98ffab2b959056fac8e554c70b8d0f9887934172ac020d931c20242adaff590aefa23242fbeb5030b79bf5b43ccaf35cce31c23743ffe0cbd0f218775c2abe087f0edfb118c2adaafa37eb67118e111ea06305bc8759416ca0c650f32bfd643bbe17ad0b9fac18f993a29a712d3b65b4a135a063d701bfd643bbe17ad0b9fb7e8e2de625a70522b32735f47156d04c18777b1f4708dd0ea987ffdfa46e1a3065e82af42d7a1e4305a185d0c118616330f1985f5c15ee155f043f876fd1946088f0fb4bfd643bbe158d0bf0b686414ea09450e7cbdca5d0ba1d790b37822bc89462d0311cb8296c3bb60bdb0fed9884c16760a8705c385e6c10b61e5b045d82bec184e17073d757868e3ffedea30b6b82ddc3e9e0c5f40a177a8e3ffeeaa30b4b82cdc189e164f066782f3db3068ca30abc875e417ee158f04748251417c2f8c96c7c7aa8fc5460a410fdb827dd1946ff59053bac275bd99e2a38fffbd28c177e165f0f2fa328c2e1edbc30fffb50b42fc209dec651c20257445f4a38474ae28c18820957061bbe28dfeb2952d05ab7e28f5a461f16dc51c237412b21cf95d21820043ebafa236b91824542a2a17ef0baf87d7c2c021edd0acfaba0c3af20b650f32856bc2c5ede2304a2a788c2c1dd723f391bfd64183de723c991856143fca0ce504f2825156646ae830ebca720d2446090f04c1bd163664717a3491182a3b2647a3237fac85f7b4647ae830ebcbfd65a485fd23864b8795c15ae1dd77d11b35e35a4708010fae87ffd74461e15048a8545412ae1fb70b2785fbc18be165f0aaf87d7c2c021edd5781855e43af20b7905b2879942b5e162f0474be88c2b3e9e236f11ff56571f19e238ff28260c3b5a2b73050c85d2c18161eab5fa4822d4151a0ba1343f82e7bf447153563166e88e1312a1c30ac282f942fca1fe5067282795db8699834911c26243ffedc23062085d2413ae17d763217708e3ffe09590b22ad08c14be0cbf0b5faf90b684708dd0fffae08c162a17150ff78797c16beea42dc11e390da046089f064f8267d0e06ff590ebcae714183dd023846e8754d37861e4305a185d0c11861eef0b79bfd643bbe1fe10ac68bc05ccd20a5b062da1f0c2cde1d7960a2bb7f30f8716790ea888d543c81dbc38a9ab13e33787ff5963168577c2fbe87030eb283194100215ad0f98bcd058787168312d3823acef661ff30515a0513db8708dd0fff857a43bd20be90b4b82cdc189e1f4f066787b3c139e17cf6cc182de5feb2094f2b8d8563465020a5b05bd85b64110615ad66606870e11ba1fff7e21855e43af286c30af4877a42d2e0b37062787d3c199e09cf0be7ae8142b1ac6c3ffac8253b0d8708dd0ea987ffd22860abd0f2182d0c2e8608c30b19878cc2fae0af70a9e85cf43b7e166f04579128c11d20a5b062d82dec10ced34913d08220dfe861ddf0ac688e5c5a061ddb05ed85e6c10b608bb0f7d82bed21861ee50ef2831e43eb21d38c861eed0c5f2e16790be28cc0447c1ff4384c487c8c2a6a7a3f0b2182ab417e6173f5da1a550dfa86179b11cb82d745f2e08bb0b4e9ef4b76870989047282a94cddee9430bcd8776c39f685150e9c823243eb20cbb19db8216c13f5fd4384c4a550c2f3608bb0f7d859e418f21f5105a887d64f7a6bf58caa1c776c39f615070b0ab650c16728b15066c7650e2c321e3932517a50e131208bb0f7d82324676e09910facafd6322871fff772185b5c16ee8143852f832fd7c8709bf5412bfd643dbdee438fffa590c3cbe8e43ffac87ffda85a1fe104ef6590f430686430620b190e146e80acc321c23751486ba43858a85c543fdeea43866fbdc942a6a8238c521ffd658c5a0c1f6921c564c2fbe0baf0497823a5fab29f78fe21f660de886cc430f2182f5c39eec702e621eb80c1106b442fa21c5afdfd05b443ca218290553059443846e8754c3ffead83055e85d0c11861e330beb876fc2de6ff5905228969c3bbec145067582bac3dde0c0b0b0585f2c2b96b7830ac6b260c3fc21cf94dc18bdc45e01b783860a828542b1a1fe14dc182e6c2f36157b04ec82c65a7059b83fe0285f6c14b60b7b05c382765ec623a00e9c1c2e6c3f36179b042d8776c13f609d12ce5829442cde1dd94fe06b60e3ffe958304eb85bcdfeb20a45425e6560e2de6ff5905228560d5c7a0b570620b18b3b3071ecf73426660e14821d4954c1c2bdd8305c983840abe71414b60c5b05bd82e1ccfa6c0d0d0c1c29058307ff596316829dbfd071fff0b6b82ddc197e09bf5741e9a0c3aee174f062f8297c157e1ebf7facb380b4d070801454182a04126e0a4f0ae7bfd643c9e952d4701877db15071f5d0aa9b820c147a1fa304318318c3fae16f7046f85b75d9069c83ffac82f7bd90716f37fe282cb42ada17ad064787cfc148a1f93048d8546c2e361ff306058542c2fe60b8b0ba5858ac2ad61d8b2e358e8c4e55a36a6f041c20055e060b010f808795dfeb21d570b79bc1f5e3f9af038faea1c0c107a08f70eafb1c0c3e1eff594a968577b8e07))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x87135cb67324e3eba15530fffa718d912617a30fd18318c2dba0bbf574182de416ca0c650f32954fc3f25c8938fffad04c2b7e17bf0f6b82c7c2cbe1fff04acb6f0c13be9f1331d9bec4b3e271fff0ac2825142c8a170f057785bcda37a1d650632a9c4e3e62f6e34389f0f0c1001fb1384c487ffc2de69c130ebc87594174a0c650f32bb04c18de172f0ff0b5855978aad9d5b718296c677e1eb5055d85bec2bf60b070b338559c2fce0c3f6d0985c3de2266d6f0b52858542f8a08c905a8833442d2216396e0c7c44e100209890fff87b955f2a0aef7cea823243a520b516c8a833442af61f110b4885e6c3c82175b051085e6512aa1da12f1b88f45078217b158227684e3ffe0c6d0e9fabe543ffe0aef0ff187e4c2aa6091b0a8d87fcc18161f1b0acd8266de14abb64ce09c7ffd77f9ec138fff875e418de1fe175e29fb7b682708010faea2f8c2cae17ef04af87d7c2c021edd5741855e43af20b7905b2831943cca15af0b17823a5d7c615357ff19f6cc6a15ffe384048564c1306bbe37eaca5f8c174216e1395d9a9ec131a0b9ecbf1ee564173e0a8d0f98afd246ee2ffc0ddf1cadcc143230e30ba57af8e2b3e156d486e8583b17c7080162f1820dc18021e015741855e43af20b7905b2879942b2e1e970474bfd643aae625d0eab8ee242f5a1fe15b71bc8f411adc5e3e3718227c133eae8304ac855e43af21d6505b2831943cca09af0517823a52dc60a0f52ac8307ce13617ad0ac68247d6dc6) (ReplayFast.packedGroup 3 0x4678d429e23f56642156d0607829153c81d0538fffa3e8c165a8793064b8593c199e1ecf05e7b660c16f21d6505b2831943ccac6c30a9a855b42f5a0bf7583182d3b0f2709890fffb0e4c2e92095704eb82f5c2fae0c3748d6afcb42ada17ad0f8bb7e8c19adc3938fffa664c3a2e1fb70fbb873dc13eed9930a9a855b42f5a1e370abb85bcc148a09595cc98759418cab062dcc9fcd755c05d993ffac829db33271fff5d4982b5c18be0a5f065f82afc2d7e1ebf04dfbfa0c2af21d7905bc8759416ca0c650f32821bc165e08e97fac87b7c2ada158d0ff082c3d6dc6a7130b22833bb75271fff6649878543cae1e5f0eaf82d7c11be0cdf574182de43aca0b65063287995047215350ab68783c3e62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1df6d0a9c20043d121fff7929832043ba21789058b854dc136e17b70ebb85ddc29ee1ef75741855e43af208b70b9bbfd6411d20c7763168563414da17ad76717c94e3ffed05305a287e5c18ae15b70427877bc17de151f0e8f85c7c3e3e0a9f0b4fad14dfeb2081eda29c54d52a5a0c0f047485bcdf0a625a754297e14e11d61ff30515829143e62) (ReplayFast.packedGroup 1 0x40087d743ffea1530540833a415d209e9044b82a5c126e1d370bc78293c2e9e08cf056785b3c2b9e1dcf7fac8793d5d061d6505b2879958c5a952d059685eb57e7a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b58 : f 58 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 53, 65, 79, 85, 90, 113, 116, 121, 131, 145, 169, 180, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 116 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h116 : (2 ^ 116 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h53, h65, h79, h85, h90, h113, h116, h121, h131, h145, h169, h180, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 116/2=58 by decide, show 116%2=0 by decide] at ek; simp [b58] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R4.H2 := by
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
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b58 : CertH5.Sinz.extAssign p w 58 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (58 : Nat) = CertH5.slot 57 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (57, true, false) (by decide)).mp ⟨i, (coord (q i) 57 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b26 b32 b39 b42 b45 b56 b58 b60 b65 b72 b84 b90 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x79e).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 65 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 65) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 65)) (b65 : f 65 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [130] := by
    by_contra hno
    have : (pos 65).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 130).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 130/2=65 by decide, show 130%2=0 by decide] at ek; simp [b65] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R3.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b65 : CertH5.Sinz.extAssign p w 65 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, false, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b65


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x73c0fdd0dee82f700f761ddc0ddd02ee0ceee09dc01dd0f6e81b702b7602dc0cdd026e0c6ef046e006e83d740eb836bb05ae01ae87570357702ae0cae8257402b83cbb072e032e869702977c04b838ba0c5d022e002ec1f380f3a1b9c039dc3b381b3a199d04ce00cec3d381d3a069c1a9de0a9c029d064e812702276009c1f1d078e038ee0b1c1d1d068e028ec12383c3a0e1c07fdf86ff02ff407fa1dfc0dfd817f067f413f803fb87bf03bf40dfa1afc061d8687028740438383bc1838103a001d07f603f6c37d817da0afc03edc3bd81bda05ec19ed827b07bb41dd835dbe0aec02ed017e833b013b600ec1f6d03b605b6e036c1d6d06b6805b079b60e6c066d0d360536f01360e36831b439f819fb04360fd681eb06eb705d601d6876b036b605ac19ad04d600d6fe1eac06ad0d56813f02ab602ac1cad06560256e08ac00ad0f9683cb01cb61b2c0b2d01960e96f06960296864b41c580c5b0d160516808b070b706160216820b4005831fb047e0de682f300f37c3b981b9a05cd0ce604e6c03983d9a0ecc1acdc1598059a1ccd06660266c3198119a00cc1f4de0f4c0b4d01a6875303536054c194d00a60726e00fc1f7d05260126c3898189a044c004df83e301e34371a0b8c1d8d8363016343318131b806303a340d1a1a8c0a8d80a3072341918091bc01183e1a0f0d03860d86c1618061a1d0c050dc3218121a060c1a0d8083070341818081be080c000d0ffa81fd06fd60bf403f50efa06fae05f419f504fa807d03df60ef406f5057a0e7af027a047a86dd416e83aeb06ba02ba865d025d70f3a073a819d069d60a7402750e3a063aff023a043a801d43f681f6b03da0dda81df076d706da02da866d41368036b0f5a075a81ad06ad782ad072d4196a04b408b587cd01cd416683a6b814d004d43c6a0e341a35828d008d43868186be04340835001a83f501f561bd40bd501ea0eeae0dd405d50cea807507b561cd40cd5026a0c6af046a006a87d541ea80eab0daa05aa80d50755702aa0caa8255005561e540e55032a0d2afc14a804aa1c55062a022ac10a800aa1f940f95c0f28372a0b950dbe06cac3328132a01941e95e0e940b7d054a87250325604940895004a0f8ae07141b15058a018ac3a281a2a05141915f0f0a070a8185406f83afb050a010a8005035f707f203f286f9417c807cb06f202f2867902797807907b941dca0ae402e587390339409c831cb8239003941ec80ecb0db205b280d907597f06b202b28659412c83ccb03320d328299009970e3206328119410c800cb0fd207d286e900e97876903694334a09a401a587a903a940d48054b802907c941e480e4b0d920592834901497c3248124a057d0cbe04bec02483c4a0e240625c3448144a0c2504120012c1f880f8a1bc40bc5e03c40dc50ce28271007161ec40ec503620d62e0ac402c50e620662c098802fa08c400c5f87d103d140e8a1b440d458151065141288028b879102914048a1c440c4581110211400883f0bc1f080f0a038506c202c2c3cf81cfa067c1a7dc3308030a06841a85829f02a140508390be04840885004287c1009f607041c7d0d820582e03041d050682814106416090401050f020702f03020d02828140408380b063e060281010201700020ffc83fe01fe61bf80bf901fc023eff877e037e40bf219f809f9807e07be41df00df386be02be405f21cf8087d813e001f411f001f3c3ef01ef207790dbc01bcc1af00af219780979c3cf01cf206790d3c053cc04f018f204780879f003c0fdc83ee40f70377305dc0edc836e016e70fde07de806e40f7835730e5c065c822e002e787ce03ce40e721b380b3980ce074e41a700a73864e024e43c700c730d1c051c808e070e7e0c380439041c800e07f660fd807d90dec05ece03d81dd904ec807607b660ed81ad9056c016cf0dde0e6c8136431b011b3006c07ac81d606d6705ac01ac875601566095801590f2c032cf86960296404b21c580c59801607e643730173380e6036640b321998099987a603a640d303533c053039320c99024c044cc01303e320f180719c363016320d18191980460786434301833f8106000641fd207e80bbd86fa00fa43bd01bd3817a067a413d201e81ee983ba01ba435d015d3c39d019d203bd02740c74c01d03ed207680b69c06d03ad2196904b40edec1cd034d20a680869f00340fd483ea40f50375305d401d4876a036a704d400d487aa41d50355301540e54832a012a7822a002a43e5203280529864a024a402503c53838a068a4145004530e140614810a020a7e0bc803c90ee483720172619c809c90f640764e06c80dbd0d6482b200b261cc80cc902640c64f0464006487d241e90369305a40ea48352015270ca404a48052079260e4806490d240e24f8212001243f120f88078986e202e2407103b13836201624131201881e8983a201a2435101513c051039120c89024402dec11100e121b080b09c06101a12050819098042078240c103413fc1410181200090ff807f8c0fe037e20bf003f1c33781be205f10cf804f8c03e03de209bc01bde1ebc1f71075e81dc06dc60b700d7102b80cb8e097001710f38839c019c61a700a7101380638f821c001c43f620fb007b182ec00ec43b601b63816c01af413621eb01ab182ac072c419600963c116001620f3103980d98c1660066205301931c02603c620e300631868c028c404603863f0618041887f441fa00fa30d5e055e82f400f470ee806e88174433a0057b04e80e5e83b401b4786b402b4405a200d01f5181d406d4406a03aa381540654412a03ca307280328869400947c38a018a20cbd04280fc8c3720172203901d91c1b200b22199104c800c8c3d200d221a900c91e049000910f8883c406c46031004bd0e880688e0510091100880f08c1c200c221a100a11fc042038220c1102080008c3fc01fc207e01be1c11781bc205e100f00770c0dc015c202e01ce1e0ce004e10c7083d801d861b600b6101b00eb0e0d60056104b00f30c1cc00cc21c600461f0030005e81e8437403b4306d002d086680268700d00f5081a84154005430e50065081280228783c800c843a420d20052186480248402403c438388028840440384306100210820800087e07c01bc105e080f00770605c019c104e00f60e06c01ac105608330013061f3c00c10fa003a0f0da005a080d043a801a8302a00ca0805003907032005208090071060440084100200fc0f83e001e0437020b8003818260006041d000d0386a002a0405021c8004818220002040e000603c3a001a0205010c800480c02003c020e000601c3400140202001c018300010041e781003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd73047985e2c16960c4b054c8f0c27a530993062987d8c1836177307754a4a617da0d5d07818224c1bd60beb0ff585dcc11e60ef306e585f2c121609f10fe88261450530f2504a28db22405308010449897243fd60ac107798cb22579309eb05f5835cc11e6081b04758d0c24b930893046e837ac2ee6096a90e4c7ffc172e1f75072b4db26181236d107844eb263eaa216106114cb26121609f09164c5dcc1e553cc984f58cf825993099306a18db0471932a2106294a3261ae6176a9864c27ac3fd60d7307798342c121631489da4c20041812098107688274416120a7705bb8abc2729321511ba88c52672a209f090a4c2fb42eba0b5d0449899265ec20c229d24c27ac13ea08929924c300456420d9b04cd8350415220cd105ad8236c1936179b06b385f1c46412789854d83a6c1bb52b8984cd8350267130eb11ec448e263ec60f129ec4c26c43ec52d8986b98202a6b130d4506a185f0c2ed60ceb06b9833cc1a161fcb1ca883c927513099307258352c1ae60cf30bb58386c5e21248984c982f4c11260a5904f5835cc1c952f0986b98dc261c960a589384cfc842eb53b0984c98342c1e160d73077985dac13d6091b0be18224c1a860bd306294f82619620f089704c366c1335360985518314a4c130c0904a2837141e120a4906194f02617da099307898224c2e7a0a6305ec82d2c2e960d730bb98f5c41836245095f8c264c12e61f7306b9823cc13d63d71050d8f14253e30bed04c98388c16ee089318c8827ac1ae609729578c834415e132f185f68fdc41c7a0f1304f587fac1ae60ef306858242c6ee13f7190a88dd446ee33951077849dc618a60a6304594adc6106233718bc0822c41e113d7185f685dac13d617c31cb8c38f41e25297186b98206a62e309930bb5823ac1ae608f3040d82fac18a60a630789489c61b9217d89e38c264c12e61f7306b9823cc2ed609eb050d85f0c1e260f33062949ec6132626b106b98342c10363951062983bc41416090b047983bcc11d61feb0be183ccc1e2526b184c98202c2ed609eb077885f0c1e263951079983c2c18a60ef3048d482c62ee60dcb04c24bcc610020c0905f683a743f560c6b0735835cc11e60ef3040582c2c15e6395118c88f8c61de209f11b18c20c41e1208b11518c30c42f01323186a28350c70613c3193008258c1031343185f6882441325383185f685f641696174b06b985dcc2ed609eb043585f0c67a3089311e8c35741d393dd186c882d6c19a135d184c887e224ba30d4506a185f0c2fb2176b06b982d2a5da30b4317a84db4617da0993068582c2c1e160d73047983bcc2ed609eb06358246c512130d186e48870241a3385107218dd425ea30e7504114dd461326080b05058242c1ae608f307798206c11d61feb11284e54618120b29069483c2242a30993068583c2c1ae60ef30bb5827ac123622518be18f1461e26089305318914613a60c529c28c2fb4101630e105f68242c4e220ef306ae87fac11252b9186048264c18920a4907928351418a60ca310d04a646106209f098c8c200410c20a610bc04ba4617da099304b987dcc15e60d73047983bcc2ed609eb050d839ac51230893074e882461aba0ca31788c5f0c1a860c529388c2fb41326080b05058242c1ae608f3077987eac103608eb0ff583a742f86089306a18984619460c529d08c39946bc229e106b487e12782317ed06ee88f8268230e0b1208c33cc1c55381185f6839343eaa082b0715835cc19e61fab0bf583a7467c30ea3044948f862fba0d329ef0c260c3ed20cd89af0c5fb418b20ebd05cc4a7861b260b2d0719832d27dc317ed16708257412320b99042c835a4117a0e59049c4b3862fda0b150bb487cd419ba0c589870c3a7441c30d730fd54fd862f862f61933082faa6ec30cf3052549d861ae609ea9db0c27ac1ae60aca99b0c236c7d42179b05968d5862f8e0dec92b0c366c12761f8894b0c366c3fb531618baa8858611d608f305154b9861d3a088306114998611e608ea9d30c28241b26093b0bfd82f1c2ece2b210fc4827b41c520a6d0732824cc15a52fa185978364418fd27a1874882644145d2ba185048e28419a20b5b046d8326c2f360a3b0be389c82634317fb0732486861e060c329f50c28241b260b5b046d8326c2f360a3b06b385f1c3f120ad30536827b271430c0104508988261430d9b0fad48286158a0ad29f90c3a6c170d2f2186d982b4a6e430a6d056949c863f120a2904f64ac86178e17671190c88041bd93d218bf68289c14ce095d0649832f41d25312186cd826ea42430b4304ca820641bb1362185b08988619c20d409d10c27941c692a218635823cc14352221864d8371a78430c0106e38d10419361f6107708fb0260430bed04c9825cc55820d730bfe87ff442012bc18bf68337413ba0e929ee0c7ec45b830ec504944d7061002340106044e70611e61f7294e0c20d417a931c1874d821ea43830a590bec4fb0611360d409760c7ecc18a536c185f68264c3ffa2b409560c2fb4132609730fb982bcc1ae608f3077985dac14360e6b1e208314c3f66324104118ad061c860e9c99a0c282419520ea90fc44b50618122a4104c94950617b61fdb064d8366c1ace0bc71720c880413d936418bf682bf43efa095c9520c7e4c1e1132418fd983c0c18453c418bd98350c104534418bf68371c178e0c9b06cd8226c104e1fdb04dd8257410121f7d18c08216247030d7305d54f6061d3a1781073583bcc15e5398186b9827ac1e253181860085fb41e320ebd06a085f0418b13a818441828d2550308fd042c4ca0619360d9b044d87f6c69030d41063887fc271031767110089c0261030c0104cd87f6c1a8208710ff849c063eb6093b05e38cc0619a208d11e80c282413da0ded0514833243f11290186b982caa62030c9b044d484062ed61fc29f00c7fe416fa0a989b00c35144c030d430fec4e8061a320d409500c7e2418a20d409100c90041b253c0185a8820e43eb13401940085e0248030c73053982b4a50031f73047982c2c1e11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39d585978c1541922175b18e082b625dab0c01046882d6c1936089b0f9d8350417620928966ac5f54116934d584318f48249ab1ffb0bcd8236a51ab17eb12088355241ab0d3506104fd562fda0cd5055e837524eab17eb04494ed563f1a08be95aac880414120d670fb38326c10b60bdb059d834ec3f120b91051883b242eda0808932ac28241136099b064d8366c17b60dc7049d82024582a0dec942ac2f741705305586488334240ab080914b08ac825f2b0a09044d8266c19360d9b05ad824ec19a20e910fc44d65614120d9304cd8aea41b36086d049d85d9c56422f250fc44ea56634a0800954ac3c4c13d60d730fa582b2c17720d78924ac302413260d05043983c92412b0cb10522825e25e2b0d0b0585835cc11e6084b06358e79415313d15852183a725a2b0a1b1a324d45616e617730fc54e45612e61f730579835cc11e60ef30bb58286c1cd6346517304c8566ec20a98910ac25cc1ae609f2960ac7d243f1134158fa582b2c17720978940ac7e2410da2f24900ac200410d60a6b073585dcc19e60ef307658332c15e6178105dc83ac412f139e585f6829f45cc931e58779887961cd60e9c9f72c30c42fca20649b72c39941bf61ffb064d85e6c794a08db06684b396149634e597d283bc249cb0b5d049e83a7251cb17e50bc04c396180217ed05d485ea41731376594b8820aa4ecb39c1050d4ed9651920d0a95b2c22441d91336584b682bb246cb0d93044d8266c19360d9b047385d9c64713165869682db47ccb0af506464b99612fa0e9c9b32c22c41de1266586cd85d9a74cb0d6705694a9963ee617809932cbc941d91226584ed85dec1ae20cf89a32c264c2f662ec09c32c35cc1e352865842c8326c1d7520658faa8d04413e12fa586798382a6f4b09950bc049e963e8609389dd2c7e241ca208d099d2c37f410b123a5866889c242e692da584b683bb26b4b09910b9a4969671020cd506cd8221a634b0c610fd08bb6457e217809b52c21b415a526a584798ea9617d60f129552c2024654b29611c4048a9610b60e269e52c30041412089b051d8e2961a8208910fc44c2961cca08c505694fc961d460e9c9792c22b415a537258600828241ba20bd10bf8836e47a4b1fdb06cd87d6c19a1252585ed8326c2ef5292585f68264c2ffa1ffd0be14b8961d4617f49b12c2a6411e60c4a9d12cd78412b92a25840083bc413e2338915184b09662c20c229a12c31646bc23825877e82572504b238104f54c0962f3617c69012c3cb466c13fc5853a82a0a5f8b0c0106b385d9c19360d9b05ad8266c19a22dc58548835026b8b08fd04ae4971614120d930fa2823143f120ad3069d8216c3ecd26c5864d8359a758b0bed04c9889144c8a3d45182287ff41806081d048e85f0c580a176b0475835cc11e60a0b0778827c43fa233789ea2c20041812081106088355c14020d011cf48e2e41c863f611e044991617da09930bfe82c5c60892245840082fb41aca09010440828741a3a30389822c200441a20ef104f8886143fa239e916028390c57e21781079082c844bd20d7305a58dc2417b1218594428aa144d0a27791b8449a1649123a89052c4aa16132624850fe9829641c960d73151c4921644722f091d824a21677f23505111c8ec141ae6337907818d012760b099305e5827ac1e4a089306a2891426a0b080105f68264c3fa6340506b9827ac11260d5d1664830c4580a2bf11e0482c842f012c059e3c8bb62680b0c0905f68264c1a16081b19bc83c2418a61fed06e48c8c277f30801060482fb471f23b090784822c41b920cb105588974465f20d7304b98cde42f021fed07608e6a265f3099304f58f5c41e26089305e98f4a271f30993111c8d62418a6297906518cde44ef30d7305e58f5c45051337986048342c16961fab07848db04128a227094bcc224c13d60deb05f5835cc2ee608f3068582c6c2f96260907924f1e610020bed04c983c04110225b90bfe87ff42f2617c30bb5823ac1ae608f305758282c17d60ef119c483c4a4b73080105f683a7441a21fab043583bc41ae617730790826c41d620b2104f585d2c1dd6360111c44e2e610020bed1d1c835946a72080105f682a041aae0e9d106887eac13e20d731d244d4e6131e2ed8929cc264c112609eb06f5835cc2ee6081b058d830cc18a53a3984c78c0e2547309cb04c24c8e61a660ad2911cc30241036091b06b983bcc17960f0b1bcc4c0e610020c0905f68264c7db20e810408830441aae0e9d191887eac18d60d730479827ac143621d99b048224a7db324d9176cc200417da09930bc0825cc5d220d730bfe87ff42ed617c2926cc200418120bed04c987d94107e2d1917cc82a8c4bd20d730bc58392c1696081b0629835141a863059079283124619209f1052c83c4c18160e0b06ec8258c2ee60cf3040c82e2c14960969054c4c1662f9608f305058a6425f330aa31dcc4de661e12094507924ee6618120993174c8314c1036091b06b983bcc101609eb078583bc447d20f12974cc35141a86229906b98272c179635e8914cc30241a160e4b05a583c2418122719079285f2c11e60a0b186883bc24e330c09052c85f641b920ef110588302a5a330c0904c98224c13d60deb05f587fac61920d730bb9823cc1de60d0b072582d2c10360dab0be58242c1de208310784825141b920f2515f48314c1a8621c095f4c264c10660df491f4c3c2419620ab11e944d7a6130a0f2492f4c202c532139e985f687fb4103a0c1d050e8387476923851174883bc413e23e690400830241a0209b107588dea4189235690449827ac1bd60beb06b985dcc11e6081b058d85f2c5721356985f68328c1aba2bc91ac48f4a41e253e698400830242f02081106088c8c41d4609930449827ac17d60d7304798206c11d60c5307818bea6168617c29bd4c20041a0208b11b644aea61136099b064d8366c1b8e17671720496a652e20c529cd4c302417da292910148328c3eba385113d88af2413e20f130fe88db24128a0dc9065882ac47a520d430be185dac11d6) (ReplayFast.packedGroup 6 0xd73047983bcc3f5608eb0ff588cb41e2537239d9687dbc6a453b23927a85d6c66c20e9b07968264458e9352385f68860c112609eb06f582fac3fd60d730bb9823cc1de6097306858392c15561fab040d83c6c1b56096b05b585f2c11d6090b1ae18355c14ee091d14928e54419720ab912ce4d70e4386201c92e1c200418120ed104e8833c243870bed071b8990c3fda0d3d0bf48ed0c2f8608231a6182c5c72a134c384008264c162e178116a187d0419e20879079287f4c7f893b43849282c5c1002178114a18b50e181230c9077887f447c112943840087d0419820cf106d8833d42fe9264385f683a7458860cb9055c824944b392c4384008264c19320b171ca88967417d22ed906228c11419821f41046e833c41e060a59073c8314c64620d431e2082ad4116521839dce8e8f41c6e08011ffe8b20c524a2d3d0475824846c492c83840082c5c440627031ca882c2c5e2a08f304908318454c9270384008f40c12420f21167282a627a0708011701835cc10963e0106308ea542f023515060c4b80e100209730bc585e0418320c611d624880e10020bed0b9e8afc41bd20f130bc085fac18c232149ffec3ba415d209e9169e8d9f43f8a0b2906948bbf41ae6084b1f00831846b820817074b8d3f4122d2efd8fa582b2c567a0bb904b183c4c16f217eb0fb88c85269fb0a0906c98212c13d63e011aea85e841cc20a170fcb82e5c4392174d16e682d6c11b60c9b0bcd828ec1ace17c704f6837b418da28149b3ec302417da099314de838245f7a0f1304b1831e4567a0d7305e583c9479920bd31e1a4bef6132609eb06f582fac1ae6177304798acf41b9617cb05c9839146bd129bd84008caf41e2609eb0bf5835cc19e6097305258d8f2657b080104c9839e412c60c79159e835cc10160bcb077883c9418c20bd30bc08ecf64eca0c52959ec2fb413261fab040d886325a7b080106ab8a4942ed608eb06b9823cc12e60c4b1b1ec5e0418c23e009d1ec2c5c403a0e3705f782fb45fba39510685835cc13d60f130b9e8258c47192fdd840082fb459ba173d073c8258c53ba20d105f48eb145db21f4106784a77610020bed04c98d87419460d5d062989ec4183609210bb987e2c3fd12cdd85f68264c1e2609eb06f582fac3fd60d730bb9823cc1de60973068587d2c15960aab040d836ac2f9608eb048582ee464ba0e4506228314c4b3a09d3069e85f0a64bb0801060483c9416f20eb10658836c42f020f09067a83124129209f1066082fd2773b0cb9055c824942f8a0825071b82fbc4d39259d8400827ac3fd60d73077985e2c1216372d0ff449a7610020c0905f68264c503a0ca306e982c5c403a361d0789827ac1bd61feb06b985dcc1de60973068587d2c15961fab06458242c17720e9d05bc85fa419621781199683c226c3b080105f685cf41cf20e9d0fd5821ac1ae61773040587e2c7dd9281d858b8ffb4403b0c0506b74ffb610020bed04c987ee46dda0c53040d8306c1ae617730405827ac3f160f130b9e839e47ddb1fe9049083bc26ddb0801060482fb4166609630789827ac1bd60beb0bf587fac1ae617730479833cc1de60973068585e2c3e960acb045582aac1e360dab05b5823ac1be6090b05dc82de41e620cb10758836c41e121fe90bc0833d43fa20a3d0ff6834f43e7a08b3077a826b410020c0904f8892b414020cc1053083c2417ea0c2d041682a0c17860c7507768371c19361f87052385e9c3fc608ef0777833bc15ea174d0746492b610020c090bc08358410220a11073a85ed26e5b0921079083bc2765b0e37058b884b2665b3b8d040048cb61e660a6311e885f0a6a5b0bed04c98274c194622350be1484b617da099306028973417de0d6f0fb782ee43e9608cb0665835cc11e60cf304f58286c14d60893078982d8c12c6218c9de6c364c1ace0ee71cba48f366b2a0c6d15d44b7364e022e091dba497365d1a09250be28209417de080105f68fa341ade1f6f154a82d8c6a9a089304f587fac1ae60ef304b987eac15d634751a0a8242c1d3a33890781897242f020cc10760827c26a9b0bed11c68b9341ae61fab1a3a8328c1d392e4d84008302417da099304058222c1d460e9d0435831ac402a1773047983b2c14362095062983c241ba63b8d8fe8835242e8209f091c6c2fb413260b0b0785823cc1de60c6b048d886364c220e9c9f46cea3413252e8d84c982fbc591a3a8d85c9835bc1c8a09631cc08d1d2591b080105f68264c6fea0d7304b98342c15961fab040d8e54418a60d6f0fb78fbd41d0a200d074e82d8c1e26177906f582fac3fd60eb10bb9823cc1de617810645823ac12161fd104f885d041a9217d3052185f0a401b0ca30781828b44a7137f584f58224c1e260aa304c98314c143608f30635835bc16c60bed0fb78fc9243eb08ad06994fbd618120d0b0565882541e113af59b108300255eb0b7b047d8f3d245eb297504c94f3d62f720af8967ac202c749209f0927aca3d4180138f585f58224a51eb08d10668829445b893f7594648208a5eeb17ed04dd8289c68493b7586008234460aa23758528835027aeb0cc507288399449aa08d09cbac2ecc15a529758bb5827ac184609d304494b9d62ece367597928ac824ceb0d6906a04e9d615920e64953ac308c11260f1307998914258eb173b07644d1d613260acb040d835e412c60c52903acda9415d93fb586008364c3e9a359506a0828c41012205505ed89504115a0c9b04368e992536b0d6905cc4c6d614121f5b049d8ee925d6b0993054a8355410560a2b06b9823cc103608eb06298250c104538b586b385d9c3ece0c9b06cd8216c16b6099b069d8acd618020a0904688334414a20e511c52494d6180208d106688328413820d409f1ac364419a12e35846d8c0941bd926358475890d411e60e631d52488d61c7a0e9c9e1ac314c586b2a21074e4d0d61dba095c921ac264c2ed608eb06b9823cc10360beb10ec4df5618a632411e8a4ef561432093895eac5fb42f620ef9067c82ef42fc535d58bfc85d8c1e25))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9b04cd894d247b70d930bfd82f1c2ece0e65179082bb253b70b5b1ec98326c104e3640976dc20246ab61ff0936dc24c410c53adb9b2082a4a55b70b4905a84cb6e2fda0bdb061d8326c10b6082704b38926a51b717ed044d87e6c1936085b04338389c49353b5b85f682bcc71e60ef3071e887925ab717b11ecd4d56e18020a0906388ce6a52b73d9b06a04c56e12660eac90adc2fb410360a1b06b9823cc2ed60c6b111a8208a44b71f751c404f16e16ea3e34962dc300414120d670bb387d9c19360d9b042d82f6c13360d3b040487fc467370d410fd88f66e14621f8896cdc2d8c6535359b85048226c13360c9b06cd82f6c127608090ff8838c43f621f88954dce34c1e25329b968d8264a45370c7106a04f26e2fda0a2705338926e12ba0a93056e8324a61370c9b04134826e3ef20bc50bbc4bc6e1b1a1ff105238ec6e19360bda958dc5fb454a636410fee83a4a5a37321b05c98d86a4a37176f130d4e46e5c360c230475823cc1d4638f4970dc86cc17d9361b9cd982fb24c370b171d0dc23bc5dd52a1b86418314a643728b313594886e14360c529e0dcefac1286201b05f68b0942eaa3e7318994806e152a27731f198a12c2ff226b29df5c200417da24731c798208c3eaa17550bb5826541ae617810fd587f941d392eeb85f78abaa6dd7080106aa833044ba52aeb85f68264c10e6330b1f258c9ac10360a1b06b9823cc1ad6176b04f5831ac1046316b074e8a2cc16ba0f0306ae85fe41c260f33175a890ca62d70bed04c987fb4127a0e3d07098274c61e60a829935cdeac44d70801074a8290c48e6082306aa85dac19820d7312e9824ac538137ab840082fb4495624731c798208c2ed61f6b0475835cc2ee608f3055587eac1b560beb074e82d741aba0d550709834844be617810fa085fd24957099304218852c10020bed04c983a743f56086b0635839ac1ae61773047983bcc105609ab04f585d2c19560b0b04a5834ac15e6382b04aa834842f021f411db18264c13a617d30ffa4e0ae1002099306aa833041dca178105ea828841c4209211db18302413260ed304e98dc2c45ea0e13052c8d754178a0c6304ec82bbc176a0bad04d683c24109217750bf78832c1d1e30e518908c6d241972fc5040f8364c15a6334b056282314155d334b86008ef3417660c9b04f382d6c1d360cd1054d8b71242970f031db14f92e7ce6284b15c54d92e17da0993049e838f4188617550629838ac13a60cf30bf58384a5097081b050d835cc11e6082b0bb5831ac55a6082295c5c2fb413262e8b0baa820ac1c56247306b9833cc3f5617eb100583a725d17080105f68b22c1b2a093d12398e3cc51ca1f549645c200417da0e9d0fd5839ac1ae60ef3041582bcc69e5370b84c982e4c45ea17f91f194cc2e73e60c230bb587dac11d60d730bb9823cc12561fab040d825ac14560beb13b98a82e17da099313f9835541dca17e505f282f541d3a25d31005c310c1c7a0c5305518384a4fe7080105f6825541a42178104608ddcc1d4608dc92f9c243419e939f384b987dcc1ae608f30bb58b454184536f38415828ac48e60d73047987eac103608eb1b294d3ce3eaa17e51bd24e3ce12e632730fb94c3ce19060ee506aa8f4cc48e53773874a83a724ee7080105f6821cc18462c251d6485dac1ae609730fd583a541d3a21738ff28de927ce70bed078182d741aba1f551019891ca64e70d73047985dac14362fb29a39c3a542ea924738415828ac1ae608f3040d823ac5f67346504114dece1002088304f287f0c1aaa0eb50690838d42e82178092d9cc5c44e2539b3874e8f58c7eea1faa90d9c357471a608929759c3024139208509359c2fb413260c53117a835cc3f562b3d074e8224c5ec232409459c2fb410360a1b06b9823cc2ed609eb06358cf441845333393808a5843fe13d3385f68264c127a0c4306aa8dd9418a53133874e8838410553e3385f68264c48660e9d0435831ac2ee608f307758286c3ec63dd29219c2fb41e060d5d1e948384a406709930415838ac1ae60cf3040d85fac18a60f3307094f74e48a20e1296e9c290c12863ad292e9c20041046176b06b9825cc11561781071085ed24da71fc907844eb4e46a60c529569c2fb43eaa24e50baa4f34e1d3a0c4306294d34e100a17f905fb4e34e13d60beb06b9823cc3f56081b04758b94a4ea717ed06c98380c1a060d3891a9c2fb410360a1b06b9823cc2ed60c6b17304c54e2fda095d04748d7825ca708231b29c2fb4132609431bea4a94e6c820c589929c364c14a608ad16d24b14e10521f889a29c2824169230629c29c364c716a20a11c894814e19360b5b129a4be4e1b2608db1f5085e6c1266356099c9c226c14762a009ec9c30042fda0b5b0fad8326c1b36089b0413826ec10b20c5905b4835a412ba0f1906a048a4e133609bb042c831641c3226749c49c3534109a0e0e9849c359416ca0d549f89c7dbc1dde0d63159e49c4e7ac608229d89c2fb413260e23049182c4c10e626489a89c21cc486a0c229c89cf5d41cca36e50ffd829442f3628629b09c371c620238e29d09c2b1c44260e9b054d4884e198e0ac7064d83a6c16b60e3b159a4a04e180217ed066183a9418e6220105b38e2d41d3617a90fd4831741cf60aa713d24978e10c60c929cf1c295415a929e386cd826ec61c921e386b387d9c1936085b05ad8371c1a7633009971c2fb41cfa0c7d074e4b38e4b860ed69a71c3aec61c924e3874d8339a71c70dc70be38326c2f360a3b046d8acd26ec73dd106e749d8e2f0a21f49db1c250c18a52b638fad8c6d446c7099106684f58e17da099313318314c10360a1b06b9823cc13d60c6b111a83c4a4cc70bed04c98310c1e660e9d1ed183c4a58c70b6904ae4d18e13e6176b17688358250c708db04684c18e3e922e3506684fe8e17d608f306c585f2c5b453ba386008316410b20dc11d004f68e4ec21faa96d1c302413261fff0582824241a120f29124a4fa8e17da090b1ba883bcc1c7a1feb07894ca8e17da099304058282c1216) (ReplayFast.packedGroup 6 0xad307188359c763608089f97c30041a82278905b849cbe18020d930ff882f6c3fb60c3b064d8366c10b6089b0fc38291c198e0d6705e38259c1a820ad3045682bb412da0ee31c178324c1b460af49c17c3b8c10aa098c9817c300417360dbb06a083c6410b127cf8bf682574691e082706138289c1c4e08ad064d83a6c1b36085b05ed8371c158e093b0fcd82024534e1ff09967c5fb4133a294f1a478268c115a30cf18338324a619f204f15e0834cc46ca08e7067382b9c19360e9b06cd828ec2f4e17db16138a13c1011294f85048364c14a622670559832cc1cca17fb04038366c10b61fdb0fe3820243e920aec9c27c389c741d284f8ff88d56c1025204f86008219c12ce0c9b042d8226c2f4e0c3b06a087fc418e2087104094963e2efa0a930fde8219c19360d269f47c5fb41b260ad31a478359c2ece099d064d8366c134e34d49a47c30041b260ad306b382d9c2ece0c9b074d8366c17b61fa704cd8c20479361ff1114d8204a6a1f080905ed820ec18760c9b0bcd8216c104e0dbb04b38e83e2fda3641158d82a4c10b20bbd04ae4d03e3ffe3357040482f6c2fb61fdb041d8326c1d360d9b0bcd85eec104e0d670b9d821ec114e0ce70bfd82f1c1b760e6504228a3dc184a0def1473831d416de1fef04c787dbc1c6e251b112d833ba51ef098f15bb8f01a41ef17ed06c98330c15b21f5905198a15256ef28e7063a8f2dc19722cd718eb8975c3faa1f6f1b3b83b2478ee0e910be74d9de1b2608ad056982b1412b2253706e74f1de2fda0cc3076482bb447b609ad07698e6dc112608a306998b6dc1b9e1f831e5282f741c320b9896dbc5fb42eb20e831d124e6de132609eb05f5835cc11e6081b04758314c656e094305e14cade11060ec3136b4f2de716e0c9f041f824fc6c6d38b79c1b82dbc7bae0bed06c988cdc115a0ad305998c86c3fda3b16919bc8f6c1da6391b1c734d4de1dea0af4929bc28242fda0cc30456833245fae28550fac4d8de1b263437045682b4c1666351305818bf5c105d3437876483a44105d38379d8982c0c1e5e2fd7074883b225faf0a0906c9822b419920ad3056c82b1412b13dd7853b8946c44b60ebe92ebc364c1cde2ed707974c75e1b260d2f06378bb5e158a0e91193249b5e17da09930fd58206c1e362771074e4b35e49ae27a107644935e1b2608ad079682b4c158a17ae9fabc7ffc19722b35043749d5e3ffe097511b187efa66af0a090fff828c43e920b4914ab837ba72af0d9b19f34a55e131e1fef05f787dbc662e34530bba87dd458ae0c2505b7838dc4ff52c5785b789a5c762e0c01065c824942f8a0e37058b832bc179e0cef057788c5c1dca0d9b04cd87f6c61020d410ff8835bc18e20eef054a8a3546ba9269785f687fb472360ab90400833bc15de0ea305f28e0441106089312e4837ac11820a690bb982e2a762f0e371b538aa6a662f0c751a2948c5e18020c0905f685fb43eb60bc719f382d4415da0b690fc882944135a0d41044d87e6c1936085b05ed8389c3fe2095d0798828f41d3a086b063585dcc11e60e8b058589b4a67cf1f5b063d85fec16a21f59061c8399273cf0c0904c98d39c1046176b06b98342c10360f1b07848a19c18a522e784118869c4b52176a9a73cb74c132524e7877e8d71271cf25b3194d4a39e1b260bdb0fed8950419360d9b06d98359c6ce92b6785048d99c1b3623db0fa4834b4101217db061d83a6c10b60da704b38978a6ccf1fdb05d38299c10123a2706494899e14123c9b196d8366c10121f4911ed4a19e168a31a69833c282410ce0a6704b38326c1b36085b044d828ec198e0bc7061d820243fe21f4914d3cd56c66c931a78bd6822ca434f082304598e1942ed536a786318281442b617ef15134ca9e14121ff105ed8326c14761f87052387e2415ea0c6d07464fc9e18020a0906fd82fec2ff60c9b074d8366c11360a3b06d387f6c14ce08090ff88324c4db60d4105d887e24744f0e3104314a89e5a0e0ea506d28207c484d2c2784048bd1c3fe124279dad827bc180217ed0fff8d71c2f52086904678880416ce237b074d82e3c3ef60af89ae3c9d1c780e0e730639888041ace0b670bb387d9c19360e9b06cd8216c17b61f7b0fd38266c16f60d3b040487fc46ab6237b17834bd1e14122d5b184049d1e17da0c1311bd8f61c1c7a0b3d06b18208c48e6176b0fb5823ac1ae617730479824ac3f56096b05f589e1c18e622010fa682d9c2ece091f074d8366c3ef61fa704cd82dec6e0d27878fff8395c12fe08cd148382afa7b0f0bed04c987ffc1d3a1fab0435835cc2ee6176b07758208c1e661f630706837bc18e6220105b385d9c1d360d9b0fbd87e9c13360b7b1783c35bc6e0f0c010bdc82f3c55ea2bd5068c8ad541a812d07840f8f81c13de21071e034a41e2eaa226b15054841e1d9a27fa9f03c27bc1b1e22069b03c2b4c1ace0c9b1a714a81e3fe2252504fc4881e580e3c078fff837ba580f0bed04c98f5ec1d3a1fab06b985dac10460f3311fd89fee4a360cee9dfdc366c2ff61767185248fee5bf620fb0ff84b7ee61f6237b04c98314c1da624fb197d828ec12760c9b06cd83aec144e2f7a997dc300414120d6f0bd8821c452b524fb84cd8366c72f60d6e987dc202441f71fdb06cd8896a5ef717ed1c9d8257411fa0859058c835ba46f717f916cd4f5ee147a0b6312bd4d5ee2ed20d4092bdc946c5cf5397b86c9824ec2ff61767145d82b4a5cf717ed04c98358c14c60c530769898ec6e76247b1d9d87fc248f70c0105048a6ec6776091f043885ec41a8217c10518895845ee933bb86008d56c18e2093b06a08366c2f822f7494ddc28241b26089b04cd8326c1b360dfb06e3824ec2ece0ad3145d8247c10da1fb1160a82bb251770a090bd8823143f12174907324dcee2fda08091d9dc2f6c10760c9b0bcd8226c104e0dbb04ae8e4ee18020efd062c821642ed20d41068c835ba4c770c0106c98387c117e0a710ff882f6c1936177b04838291c1ace0ad30436823141b1a0df906d08315257b7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17911faa83754686a0c20b4f0c7ffc1972086f049782e441ad233e6bf70c364ce1c20a31040485f6c3fb60e9b06cd85cec188e0bc73c7097384115a0d2d056982accecc15ce1860083b2415da0bc1044682c34181a7660bc70c364ccb424aa1055982b4ae1c30d9313ff96e0415a608ad2b2057d861462080905ed87f6c19360d9b044d8256c14761f5b26108364c3ffe0ac5056983b4c54fe09930fff8acd416ea1fbf1cf38258c16c63ad2b4b0c5fec57fe0d9b051887f6c1011416186c989ffcf2820ad3216096e02ecc33fb506ba97e841b260cc3056996e04115a0a31040485f6c3fb6083b074d8366c2f36173b04538369c19ce0bc7064383b2415da0b910786930043f061fa3069957e861b260a53056289ffc1462080905ed87f6c10760c9b06cd85e6c15761f87052388f6c1b76316505ca8235411320858b2d0d7a84158a27ff05188202417b61fdb064d8366c12b61f5b261057a861b261fff056996e04146208090bed83a6c2e762a7f2550c22b456c972a186c987fc417b617db0fed820ec19360e9b06cd85e6c3f0e0a47066385e9c2e760c47067385fec178e0dbb064383994108a6a211473831d4ba424b21056996e04115a6920a590c364c14a60db311ed83a341a5a0af4ae90c364c18c60ab3056983b4c115a0aed04d692484d2430a3115b252486828217ed17ff8dffc7ffe67810bf6826743fc617452d10832e4168622e704c9568861c9a0baeb510c7ffc1dfe0dff072b821dc3e9e0a5f0bef9d08454fd4c2184488f1bae8435bc1221089ffcb701442186c9828c4e0420d8d06d9839b2e04317ed06c982e5412ba4fc106d98d4dc1d194fc186c982b4c1cda0e8d057a832b4c1015bc186c987ffc18c60ab3056983b4c85820a313b6082bd483820ec9055687efcc3820b950ff1829d473ce1745065c821bac3830e6d05465070618020dc11af082e6411f21fe2bb60c5fb4195a6081070a82574172a6840b560c359c58b60c9b063882f6c3fe142c1860085fb496821ff105ed85f6c19360e9b044d8396c1df61f8705238331c188e0d410bca839b4151a0af50718832b4c102095d05f182ef4138a0a5105d052d0618020c7105388350411360a9b064d83a6c1d7609fb0fd382714f4021fe2bca0c300411ce0ce7064d83a6c113617db1a4050506115a48412b2087fc42fb624e33d205590618020c71044688ebaf4830c010bf682f6c2fb6083b14738326c1d36179b06ba8226c140e0c8706a085e549802095d044a9a106197a0ed4a420c5fb41c6208090bed820ec1d36179b06238339c1b76608133c0c2574197a0bbd042c56e0618020d933b8087fc417b617db0fed820ec19360e9b06cd85e6c113617bb053d835ec1df60ca706b385cec19760c47067387d6c1b760d41056987ffcde022a7f0600822b4c5020ec907188a2fc15420b50b140c300414120cc305a483a441cb25081145f8215415420da10fa1834e4138a17b915035420662a660819e0882e8c14197f01852183a541b696f018bca83bd4517d77018600828242fda0d930fff831c414e20d41162d8226c1536099b1acd82b4c19360e9b06cd82f6c1d760c0707838371c11ce09fb0404827143e926a01072682afcf402095d077e8316417ba1fdd06995e80612322a80ad00c2e5412b96a0185768ac841e1a400106ba9e00284030bed04c98388c12460912a600c5fb478220ed5056e833744ec57801a4008f0441dfa0ed4a400c5fb412ba0895047e83b5280030e4d06774fffe1c9a0dbe97ffc39341b3d37ff872683afa4fff0d9305598f7fa57ff0c0106fd8ca042ff53dff86008364c56fe1ff105ed87f6c19360d9b044d87e1c148e1f5b0bfd85e1c178e0d410732836cc1d1a0d8d057a82a842f2a2f7f069682bb25eff0cc305a882344132208f495bfc300414120c7106a08226c15360c9b074d82d6c17b60dfb06ad820241cca0b4905628f1ba54ff0e4d055f4c9fe180217ed06c98fdbc6dde21ef171f8f4fc657e3abf05298338c15260c93056e825747e4e0abd0732836cc537e0d4106388bc6a537f0a9b05cd8d66c1d36179b07238211c7cc93abf9a578ecfc75b532bf86008219c12ce0c9b042d8226c18763480945fc300411361f8705238350415ea0c7104c64ecfe2fda0ee310278b57c12b93d3f84138289c1c4e0c9b06cd8216c17b6093b0fcd8bb6a5c7f1fff04bf8ee7c695e26df1c1f8399c2f36178d055f85df4605d383f8bf687ffc2f1a0abf0bbe82a4c13c60bbd19ef88bbc107533df86008282410121ff105a48fcbc194236df1d07826ec1b361f5b05a84db7e50ca0826936fc30042fda1fff12af8b57c12ba082706138389c19360e9b042d82f6c3f4e1f9b0ff88350410e208130bc682a4c13fa0abe96afc268c619e0c9292afc30042fda1fff04338319c1cce204f064d83a6c2f3632db146d8209c19ce0c870ff88350412ba3c1104d08268c1a66178d066e83b54157d3b9f860085fb41b261fff052989c7c10ce0a6707338259c19360d9b0bcd8216c113608270bfd836ec18760d41073287fc41d4209a10559826cc2f1a0abf12c78257419fa0858938fcd7bc180217ed06c987ffc57de08090ff8838c42f1a0abf120f833f415260e93055982b8c2fba0e651f9785fec13420d9b044383b52483f17ed06c982574104e0c9b06fd8269c1cca086305598324a57df0d930fed8cb6c1b360ab318d04d7be3ffe08e3054985df42f1a0abe90f7c28243e92350e9777ce45417d936ef8518820241876085b04b38f3ba45df179b18174f3be1462080905ed820ec1936179b0413836ec741d3f6f86008a1bc3f020a31040482f6c2fb61fdb064d83a6c1b36095b06b385cec3eb617fb07328b1bc14120d93052982b1447b60cc91e37c254416a12c6f86c982b4c115a3ca507644a1be1b2632cf13d78294c529e08e315b349ebe4f9e272f1a57822b46b5d23af86a082bb44442089a9ad7cdabc18e23c210fbe8c0bc15da179b04e3825b26d5f0c0106a08226c3f360c9b042d83aec10ce384e9a57c364c7d1e) (ReplayFast.packedGroup 6 0x8090ff88328455b60b30ae64c300414120cd104688314419421f8905a482fc2b193080105048364c1b9a0bcd0be683b941aaa0c9506909ac243e8208c13a2483a9496921f4d054a839fa96930bed04c982a541d2a0e7f352492b4419720c250fd7972241d3a1fab0635835cc11e609eb050d83c4c11260c6305518323418a6094704b18216c1a3e0cfb050c829c41bf16a4985f685dac3ed60d730bb982aac3f560dab067a8b8941d397449abc482bb41b8e0bc7064d8366c148e1fdb0ff882004192a0d21054a9ac241cfe0b412b2083232af131f4d073f96e24c6e27b90adc4c3094f0127b90a5c4c946cab620c250fa69e0241dca0d55054a83bba9b130c01050485fb4175217a90fd485d3c159e09cf0bce8317486620d9b049d825ec2ece2201128d832e4f6620e8f0fc4833141ca20e38a544cc644aee20c25298458a26d9120df6a144d8dc4184a7808ae44c220cb6116c8998c88298412e60af306b983bcc17e6082b059585dac1cd64088a844c3554de120beca044c2fb41dca0d553784c3a541d3a0883260483ad417854709860095cc42fd95b09875189722d613080104b0888542f01530998c8957c4b011430986619784417055d098661838e4167209190fa1554261ad20c910fac51426d8120d25061299822d21326c505ad524261dca1f550415838ac1ae60cf304b98342c1c164a08bb04c29bcf4120b2eb304de02481e1460991ba82d42f4130c7b369883614be614a09877882004181209f104188fb9466e15c0984cd8ebd2d81336f3207853026181208831d408e8841c920f10bc04d25c417d9580985f6825cc3ee60af306b9823cc1de6176b04f58286c1cd60f13233883a72cfe363f105f651fc617da55f12e78835cc105675f118c898fc616e60af30bb983bcc19560e6b3a785d7c659ea1f54aaf8c2fb413261fed2b78835cc1056176b04f58224c19460d5d0bae82f0c3eaa09431d9e8c642ade3097318c898bc414560e2b0479833cc11d617eb289858bc610021f5510b985d52b9e30bed045587eace9e346b1074e553c617da097305b982bcc1ae61773077982cac19560e6b29b8503c610020bed0faa85d5413ca0de5293855dc673e60c8304c987dcc5dde38f304798310c44355371a358902c2c6e30bed04c9820ac1456247306b9823cc3f56081b04759e5c61846088306418f34a92e3082b0515838ac1ae608f3067987eac103608eb0bf583c4ce4e2467185f68264c1c7a0a63150d82f0ae4e35131074e549c6132a0e951ec0509c614120d910fa8839442faa1f8906c283cb41d920ded045a85cd41306080d078a541c617da4db105218250cfb626bb106b987eac567a0e9d04498e88445920deab5d8c264c165609eb1d108224c1ba63d62bed8c94e4126a2901159e536c6a9620bc2bad8ca76c7c6955b1a88896b42cb63543124d8516c62fda7631077e820f41ba949b1994d8856c17da76b112398208c2eaa08eb059e89a92ed630bed1b25824f4584946b1852183a542f695ab1860085d9c716a0d9b057085d84571142b1864883502f963643104f6572c68e621f88b658c8f3475e94cb18fba82b7ae96376d1042c552c617da176b0fb5835cc2ee608ab0fd583cac2f6a0e952058c3a7411063a20af98c3a4415b16f3184928e54476ca0822ab98c386412327ad0a398cb9d41b257b31865c83a3c151e30e506c283a4472ae09baa198c330c13760b2719d25b4c61412093b04bd87e24198a0e51059c5e4c62fda09bb05138b18c17317131859882022a2630bed04c983c4c11260d5d159e83ccc17857631860085fb4133609bb04438289c12ba3f55047e827543f2a17bd06a0820843f316c31871297f42986308f1051282bc2a86308052418590c614125dd106c95e0c61b72511122c85a0c63f2a0d40a418c85247ce63ac8a818c2e542f2a095d048a83502bfa30b251a328206c5b122ce2abe8c2574cfa30a0906c98209c144e0c9b06cd8371c127617671590827b4bba30f2d05968dc843f1175d1931a8bea2aba3099304298355c14ee29251db28e54293a31761057083502a3a30bed07898224c1ac63f24af68ced8441356ed18fc6825341c1d76d1860085fb416320d193d68cd5ec12b95ad1843983bd4dea14ad186118208c190634e6b168c200417da099306b282d94193e083f066f8355448e6082b0515838ac1ae608f306798206c11d617eb153a57d461c6e251ab7a8c200417da0993071b97944193a0a9d07118248c1a4608d706df8fffc1c2609eb06f585fac1ae617730679825cc1b560e2b22c8829fc1dca17f506aa87d541a421f410bc057946dd22098f32c8832e416de0cef3bc89ab0418020a0922c89864419360b5b05ed83aec3f76174706e3820243fe263110fd8831c43f12093b06cd8266c1a8209c10be082f3c195e0b851e0082e62ef236a1105f791644b721479187318e322f7230a9506aa56e461dde0aef077282a541aaa082b0715835cc19e617eb044983c4c1cc63f12b2c8c2dbce32145918bba8e98466662aa519b08af6ae3231f6f200089feac3230a09051d87cec85221f88b748c30942ff2098f05b787dbc14126f1106cd824ec11761f8921489a8448e214291860085fb43f620c6d0ff88ca9c17b60c9b048387e1c148e17a7057a82a341b7a7f11055083152fe2309291ee092442de231fdb0ff891c44d4220a7106b751c464c360ceebd88c5fb413760a2717ba9e80458c553118fc6898d2c6230d930756881d2fa23080105f682d943eca09df050f87e342ec635d5141283432d2230c830619524463e8a1fe2b888cc56c1b255111850482224109208733b08578462fda0cdd05ee83162ec23461106c282f3acc230b75066851846681e327f310894842d42372110726822fae423084d1daa548463f1a0eeeb108c7ffc7a7e6ac13950831c414e2696107329fb841dfe0dff072b821dc3e9e0a5f0bef82c7cbfc24161153f57f862fda1fff0518820242fb61fdb041d83a6c1b36179b062d87d6c190e69e12fb0831d414ea27570fdf82afc182a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b6306cd8266c144e0d41127a829441c320b5b0bad8326c1d3617bb053d821ec1c721739072c85d0cf6220d9104ae8269413060b69076c53be661924af905f68224c1d460aa3074e8f58c72914af98fd5831ac1ae608f3040582c2c62915cf995b18366c86614cf984ba9eba2e9f30a0906f68c9241b8e17c7064d85e6c147608db287cc234419a20c511ae85fde61c0a4f78afbcc5d9c1b365c08a7bcdd6c41b9e2b6306cd8266c13760a2715298d9048e120858a9bcc20acebe1637986b38e2d419363762aebcc39d4132a1754a6bcddfa475e97579840083024164a3465040d8286c12360d73047983bcc10161f7307858f8c2bcf30a0906c98304c90b20ef5343c837343f9a0b4f0ba78377c3efe0cff1d7a9e164113617bf064d838bc180e0d8706c8822d42e6a0983078a5a1e62fda0d9331dc8397417fa0a0307018340c16ae0e770667830fc2ffe0f0f1d7a82014f272099b065c8366cec1163b9b86c976e4131e4cb8aedcc200418120bed04c98359416ca1765054b822dc107e093f0ffb82d5410560e2b06b9833cc1a1608ab040d8382c2fd6395104f883bc411260f13041882a8c1e120c5306e482f241e660874a65cc2004ae7208d705bb90804111e09eb0ff58c3241ae60ef30618820c412e60d0b04858b504f4721780ab9cc2fb413260df72e9c9f4e43ffa0d57053b821fc12ea6f3124845f4e6f0b20aeeae9cc363c75ea099b06cd85d9c103e2201261c5e4e610020c092d1c8224ce27309eb0ff58c3241ae60ef30618820c412e60d0b048585e041e127a399ca88d992b4730801060482a8c1d463d6317988afc4729221511b188cbc298730bed04c98364c1136099b3bf48326c1b360c0706c38351c1b8e08e7049d8261c2ece09cd2e6c820b4165a0ad305999e7642ffa1ffd06ab829dc1cea6f3105e185dac11d60d730479825cc1a160a0b25045e76685b2092504129eb641126253904f587fac1b860d73077982c5c12e60d0b04858b38c94117ad984c982a8c18a6081b06b9820ac1cea75f0a16cd11641cea7298ae6cc28241b260eed0636821b42faa1f8905698d6942f0a3c11078a5c36614120d93066182fe4184a08051a6987fdc191e0af7067b82c3c111e3af53c2c8226c1536099b05078326c1d360d9b2d8c8361c1a8e0dc70fbd82a9c13ce093b04c385d9c139a2201252c835b41e5a0b2d0fc482b4c4b8a097106f1837e417660a19058c8230a94b30a090776831b42faa1f89073a8dbcc6b4a0ae50faa5d16688b20f13073a996c288b30e751c695e1663faa0975058b9b3a290b30b8d06a68e24c1e1e0c8f048782bdcd9616f998bf08353a9f330e59071c5de66150e085b05dd59e663f4a2201155287fc440a60d66a5ccc28241b26093b05e38cd041b9a0bcd04765b66617da099304f582fac1ae608f30fd58206c11d6797104115c666ed3238e3127a9dc645f257e99860085fb41baa503104ea5da6649ea3b231a298cd828d3317451dea5ea6613220a9115005aa6615420d40a54cc2534e5330893055183a8c71cd429985048364c91320dcd05e69e264e2320ced0fd29ec62f1330a650bd29ec6411d94899b04c85e94aa323340b04cc5fb48a324b190fd2823f41dfa57d0bb8cc3cb41bd957198504827b418522654bd8cdfba4178d5b198bb39d462d63322a50fcd52c66c03277e911008359c2ece0c9b06cd83c1c144e53e8ba8cc8804b3d15519851d9606412754519bbf49c862f2330d93062785d3c139e3606b88cc28241b260dcd05e685d3c11fe0aff0bdf82bb41aea0dc705e38326c1b36089b04139f062e43354192cf499f441b367c1984439afa2b8330d39055287ce2983336531c795d0661d720a8eaa0cc319444020d670bb39606619360d9b078393ba2e033086d0636972c2c0330d7533e8967a4efd20d9b044394fa2efd3099b15d48366c1276176732188ac82d7d317ed3cf48939ca7d30c010bf68375413aa0815060a937a6d062095cbaf4c375413aa0a152d00517a61b627d10bcf4ddba4180159e9849d82f1c2ece7cb11590547a6100a0d7d3168507a671027ee986cd97ba6110e4ee8b774d274418014ee9a2d88bdd2edd308e104f083502cdd30d850fc451ba68e623a60bd74c7dbc131e62e8b574c30042fda62293d5483502c5d31fff3674821dc14be4508b674c326416de6f68ba74c2fb410560a2b0715835cc11e60cf30fd5823ac2fd60e9d1cb88208afed3098b05e58b68aded30e37228485e842ede0db90600828241b525fa906e882f442fa20d8906bb823dc1912656918c895dc41a4a52a8b2b4c275c140a0bf105ed85f6c3fb60c9b074d8366c148e0d670fa382f1c44020873214483bd410020ee506aa832541a420a95074a9ac24176e1f410ba087d34131a0a8d352498c4418c609ad256883b4c2f8a08250612974a41e262761195b57ea6a3520d251a3295dc410360c1b050d8c6441ae617730479820ac1656176b0655831ac10020bed1bd983a741d2a0a4306aa87f0c1bca08353584838848d6151a9bf548281495120df6bf54c3bd4ea515ea9b3548257412320d392b54c22f410b166a985b49784419b17aa9870c82944f2620859045e85ce2a5530bed04c98c64410c20a6104b982dcc3ee60af32bb8835cc2ee608f30779832e417e6082b059585dac3fe60cab050d839aca11209e504aa83a7414860bc30641830d4106a0c532a78836d42f5a0850ae94c2f0c1d6a09b528385d4a6c512177104778300414120c1321449c8a41c220911042082a2416a20ee50bad87d6c1aaa0e9b06cd82b6c3fb60a95042b87d34e2617229a6c496324f851622986b4832441db17c29840083b941aaa0d21358482d043e8208c1341485fbc939168298bf68364c16460f232fe487d34152a0b7eafe4c2a5416fe0bed04c983a54d4924ad1065c8309412de5c89074e87eac18d60d730479827ac14360f13044982a8c18a60963044f8286414e22a06a4e4c300414124b8911008359c2ece1f67064d8366c10b60b5b066d82f6c13360d3b06a0973243eda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f0ba785e7418ba0e8f3c5a85e84da4978b5a6928ad8ab16b17ed06c995994aa6a0a0307018240c1a0608d306ce829bc5f420b2f3d048366c13360e071d7a833442eb60e9b043d82e1c19b208b50f9a835a4125a0f14aa9ad3354d86a176f389a5e4d61d3a47f13f8085f2410a171359d7a8378419c2089b04cd8326c1b360b5b059d8301c1b0e0dc7049d8261c2ece5c3511009f0d484e20eaf2d125f0d62f9e5a24ae1ac7d7cb4496c35ba1a8207ce06974358600828241b260f05044282a1416a6509504d75c0d6cb0a63793b1288804fef277d506e785f3cf62977d5850485fb41b260d9106689b89416b6175b0fad8236c19360e9b06cd85e6c14761f3b0bdd829ec1d0e0827062d82b6c2e76087b057d82e1c13761ffb0bea943948dca0b2d0796824b4c8620959056987e241d8a749506b48f784aa120cd904ae826941a6a3a10a66ac5e8418267555048287d7c1d5e17cf32c298de4ec4a220115b1836441b360cd137128296c1db609bb051382d6c2eb60c9b074d828ec3e7617bb053d83a1c2e76087b05c385f548dc97555860085fb41b260cc335ca85d4c2eee0b9d042e8394c1aa6096f045798de41cea2b6306c88366c19a2099b04dd82c9c16b6175b06fe8326c1d360a7b0653821ec3e86585506a0829441c324331065285ce2b0ab0bed06b483164134a0a05311490c94160655f118c8825cc15e60d73077985dac1cd63d1505e15ae56141217ed06c992d94a92a0dcf04d783644cb0a63793b129b89419a20b5b0bad87d6c19360e9b06cd828ec2f760e87041385cec10f60b8704dd825642faa50e5059683cb4125a6431056987e241d8a74952a84835a47bc209a51d125d256830a48e4aa4ac300414120d933d8a83c14110a0a8505a9942563f9e0d91066882d6c2eb60c9b074d8226c14f60ca7043d93992f62b0c0105048d84ccb0a38b51d098ad8c1b36099b052d83b6c13760e0705138249c174e24f538cc82d6c2eb60c9b074d828ec3e7617bb053d83a1c2e76087b05c38229c2faa46e5072c839d4e7ca0eed2a0a82a4413220d410fc4906141c320cc5288255056180217ed06c98330c2e6a08b506ee825742f060919052991f941a826025052882d34a20a0cc504b651f9618020d15041097a14938a09ccb9f2c28242fda0d93059683cb4125a6431056987e2416660ac50728890d491ca0b39288282a447dc208430ba191c241b320bc304ae85e8c16060b15061e51b9614120d9306c894394165a0f2d0496990c415a61f89056283944125248e51f70835a4134a0df1076c834c441a948e5b5c28bb54139950e58600828241b2617350776822d41b060ad3053687e241b0a0ec90fe082034e8494b6587528369418e65d6506c89359419a15d6586e787f3c50254d658600828241b260b5b0bad8326c1d36089b053d8329c1ace087b110082a14135e1fcf2732d7424aa122374ab32c3004141217ed06c983734179a1fcd06698317c11fe0aff0fd7838bc1b220e753ad285e8419a20b5b0bad87d6c11b60c9b074d8366c2f36089b0bdd829ec104e0b8704dd85f1c116a0eed04c183a943f4a095d1f708f64c6bc2091906a0822f41ab20a51069c5d696da4a17ed066888e9416b6175b05728326c1d361f55041382e1c10560a2b0715822d41ae608f3067982c0c130608eb0bf58257417860893051e8250c56797ca5b6528317caf896ca586048264caf8a09050582834dc109e0a9f06af87d7c814a7cc506f085fda814b6f25063297c96ce4a2200b792df3142fee71c505029e0c2ce4b0a0906b387d9c5f8a0c9b042d82d6c1a7650f8b192c2b3cf231432586c98323c1e1e0ad2b692c3784b4494d2586cd826ec164e0cc306dc8c3942f320e0506fe52496ed8a77c4b892c2fb4168630211df598bc4586a3464b712c3344404a74f8bb12c371c2f8e0c9b0bcd8236c93095a258670979e2d44b0e75222c98314783552258bf383b5c1cea44591b7985d541d2a3c1aba12c264419a20b5b0bad8326c1d360e87050382e1c2faa7fc4b012c5fb49c0a1734bfe2c5fb41e5a099127028d692ef8b71c52be2c21cc85b167c584c98224c1e2651d1055191e42978b43c505f682bcc57e231e4a1e2c2fb412e60af306b983bcc2ed609eb073583c4c1126352d06ae8f1c2938b0a051af05c7162fee7f690fa6835cc10e61f9f0fd58fe8ca3a176c586048264c2ee2664505828225c1a6e178f064f8257c2ebe0d9f3e62c21cc17da0e7531a29bd141ae609730fd5983141d3a62f110a4838ac810a3ac8b062c2fb43fda0e953a7485d52de8b0801041585dac3eaa17552ebc8208c429217e5075a826d4cfe21780b1a2c2fb41cc2086105308c64412e60b730fb99e1641ae61773047982f2c2ed609eb1a3187fcc1a56249506118224c5d660bd506ae99fc2cc8b098f05f68264cc08a0b1d078e8355c14ee091d0bc983afc10e655d1149285dac11d60d730479825cc15d60a0b05f58c644544a0f12b022c2c5c17da5b85064e82ddc1b7e08010604821cc840229f1389c56e16be0a0ceeb5c2c300414120d93044d828ec3e760d6720c2835043f120ad307388b702cb0b0d4705a38326c1b361f5b24c2c234419a25185854882644830b0c0119c982822bd0b0c0105048364c6c2638b515b183bb41b360c6d04368266c1c0e0ad3127a82d6c2eb60c9b074d828ec1d0e173b05c38339c3f1217d52e6c826446b4a1fc10bc283b22810b0cf306ae89d52be0b4b05043082984f60a7d050400934142f017b05840083604d86242d8a582c2004860a0d8136189d162860b6d053e82c21cc1cea51e8b682dd5e4f2714d0584b987dcc15e60d73047983bcc2ed60a1b0735839d4983151058bdd829ec9f314105863288804d2121f50b702c368413a94e05878a8377411695605860085fb41b2617e133fc8ad8c15a60d9b05968266c13760a2706a0893d414a20e1905ad85d6c19360e9b0bdd829ec1d0e0b873bfc839641c720ca5042c9e80470494ff9861893be2eff30d9106c18b352cff30ac5060085fb42fc2) (ReplayFast.packedGroup 6 0x6e1d86db836e4d439761d8668823447746779921e65e8763ffe54ed055f5a876fbda17a131f682fb4983a0c9d059f953b497da0dbea60ec2fb4b03a0f1d051f953b497da0ebeac0ec5f84f3da5fed300e9ffb41dbd601daa7687cfcffdb177526bc57fb63faa77ecb7f6c20041d026eecbbf6d3bb4152e0cdf06f0835f43fee0d4d267c52fb63eea6ee9170499532c7db0e4f2a769be62fbdb55ed0727953b41a9e1f753da6557b6d3da1f6f2776517b68b9a4c4cbcf6c2594a9da0adeb4f6c3954180217ed23168239419ca4cb112d257bb63faa7eacb776d53b4172d4eedaa76833baeddb33e724968366c10f609bb074d82e642eb60bfb05a8828e41cc942ed910097de486d95ced850483344636a08c92736553b61afa098f2c16513b6dcda0ceebc76c3004141217ed2a168384412220d110ff38345c1c2e0a0506f082d4416b6175b0fad8326c1d360d9b053d8209c10f609bb2f5450db61d4a0da50539888041ace0b670bb396b3419360e9b06cd83aec3f760f27073d8266cbe19416d86dc8ebd4be4a5eccb736c393491194e6d85048e14c7aea32530fc4519b61bf617fb064d8366c1136082704dd989b675ea60cca136c7dd48c5a17e104688314419a20eed066685d34e22279ad30d682cd415361f9b064d83a6c10b60ebb07838341c1c4e618d056a8216416320a54add6c5fb4c31a0dd504ea82164102a518ca1d6ce544149a0d0b06b9827ac11260f1307318358c471979ad8fad824ec18020a0904689ea64cc2161ad846894614cc217ead8bb795ab2bd5b0dd504ea82054b40176ad843e9e8b2ad5b46ad043290a628d5b5aad388c98262b55b0c65214c5aab614f60e7b064d83a6c1c7677cca156c23a42f317cad844d8ec6c3fe2080926e683194cf9964ad86768299411d978ad8ff083b5ab15b0801060493fe413e22b710778582b617da0d0b0585835cc11e6176b04f5831ac1e26089307518d4b4b51a0e9ca596c364c178e17672b668ac82865b1fa51b915f4b61b263bfb3696c266cf3d240ccba96d17a4143d552d84008c24c17d9452d873183514b859592d84cd8ebd4d459492d84dc83b62e25b082705138389c19360d9b042d82d6c12761f9b159a558b61b5223cd3774518b61b527e8cbd16d4b3498995a2d855887f22d45b22930600528b611361f9b064d8216c1d760e273616570b61b5a08b2b616c5fb4f4022c63062c550b61c9a4c4cb216c2fb41326080305ea560b61c9a4e8cb416c2534fc99482d86008375410420c58b016c375413aa0859062c8368410420d40bbe6c2d6c1b8e3300b3e6c28241136099b064d8366c16b6093b046893d3419a143cd86008375413aa0bc1354c53736113622212b8c557362fda0cc323a65173618ea71cd0632888041cea774cb8e6c39d41b720a750f9f9a844bd9b0d9310f19d894e9f256cd84f682cb46d4946cd86a682934117d5acd8bba8a04ad59b1fa5110089994f62152cd8fba9f334140a5e8cbe66c2824b19a0d9b049d82f1c2ece220104f69c064dda158cd84cd8221c144e618d3f4c9bb42c19b74b1062c5033613760a2717ba98634e9614f4d85a48b14aee9b6725053a87cface9b6f993c8c51d36117a1f42bda6ca78cca995b4d85a182f62d69b0c0904c983c94148a0e4507848314c1c5a6910b6a6c2014949a0cf0baa6c366c1336414cb2a6c5fec178e2b2104f6828241b2646e91d30836cc74e9414dbcf497ba2fc9b087336cc9ca62dc9b0c0104cd826ec110e0a2722d883504c31a6e050fcc529361016090b1f51835cc1de61feb04498ca8c56794c4da7468363ca89b0c010bf69813411ca0ce53426d32c415be0db90bf089692c09b418d05d2833bc3eea17e127c6c30042fda225b06cd8266c13760887051398634e71b0dd504ea976341042083d26f4576361802458d0bcc836841a81558d9aea85d8cbda1458d8bf6986341baa09d50bcc82454a31b17bd04ae5863649ce17eca0c6c33bcfd1b1f752f46c36e42fc241e8a746c39543fde468cab46c5dd4efd27198a346c2fbcf51b488d1e0356a367ac62150b546c266c13760a273a4654a3614120aa9045487e22f91b0c010528828e4536a0d40ba46c21648e120c58b246c282413362f9506cd822246369488d86d49bc3418ea1775058b9b3a415dd5f0da1849aba2de1b7d390fea957d417f20c25071282f14162e09370bb785fb41b26720d0fa987d5c1cee0d5f06ce87e74d41a0c130ffc85fe41e3e0db93e06829bc1cea36f3176882d0c2ed60d730bc58392c1696092b05ea9483468e67124b506c20141bc20f0eb906c207cb819520d9b7583a5414b22120be06c2864b9f15c0db3fa8319418e60a7304778300414120d9304f782b4c2ece0d9b04cd97fd41c220911208257fd6afea0de11d7a8201415ed57f5b19299c92cfeb09ef29fa83c5c1bc20e7506dc82dbcbea153f5840283b5c2fee1fe7073a9d7d42f425224bafac36e4743555f5858b8300414126e752eda82b441ba20bd10b9b821ccc9ea46f5337a8275caf8a0cb90492996d2cdeb0de1357a51bd62f424af504eb9abd6bcea3724a57ac218463220b730fb982bcc978a1773047983bcc1972092539ba593d6aaea17a106dc9249419720925061b8364419a21f5b06cd87f6c82ea09d704308c64416e61f73057985dcc11e60ef339bac7fcc19560d2b073582f5418120bed073a957c4f269557586dc9a8941972092532da830dc13ae0d9106f08f49482eb0a0506f082fc2bceb0d91061b5b9d618020a090520839041c220911068882c4417121789064b87d5c15ae0db90fa882d6c2eb60c9b074d829ec104e0d67043d82e1c1c2e17ed06c999ed415a643b504ae95ed41a2e0ac5048c838e2af6b0cb92be259ed6165a0d83045a5eed62fda43b504ae824641c725c19065295aa2876b098305b483362bb6b7ca5045c832e41a4a08ef255a596d610020c0905f6839d4abe2537906b985fcc125608ab0fd582f541d3a47f13f8083a542f9217550428838ac164234e4a55ac30042fda58b505d485ea4109e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa090fff9348c12820d8906f385f5c18ee0d772a76836dc840609d7040299f0a9a4717ef2c9182d3c17be54ed3c91dab0cf58559238fff9f08cdc460a4f0fa7953b4129e42030402833dadc477a23058b9988ca9da4a42b311c3954d58656c2bd11c7ffc17fe1fdf3d0e83954d5860d0f0bf090d0af8471fff241195f0c1bae0a4f0fa78333ca9da094f21019ab0c19ed4823840087ffc19020e97072b82d5ca9da6ac337f69df0e840617e6abe1c38dccf871fff3f6182594156e0e9f06ef85f7c187e0d3f06d49d70c1caa0e4d073a98b42eb870cdf210187dd4f9861ff704ef829341b7217e127c69030c180a752cbf61d53b42fde0cef049b9ab0ccd8556c38bf09550acd8717e12aa18f01af5870aff3ea1832fad58717710402827bc17de62c384c79b30c780d7cc38ba6958b490056cc3858b9d30a99870d6126185d30e103e0da90bb7823bca47a0b8d2d219d974403a0db906779030e2fc21fff0fb79690c10fa0def0ba687dd4ecba0d6f05049b4b48cda0d9b0fad824ecb9394343a6a19f50e18ae17b7062f9590a9a87480307668f01aaa870df707669050c9286480306ef9b90a92870a090bc487f9c1d9a4802a0a1c365c1d6e173f27215b90e15fe5642a721ddb741d9a080eab21c7ffc3f6e5c030bbf5e90e171a4c02ad21c2014d8856a438ff08275a94871fff055f82b7c137e0cbf06db82efcdc056c438439953b4949a4bc51e03913b4103e08ef291e85d341412099306c9836e42fc20da90fba9920c110a0c8505428262416a6085f21d6982b4a62267c52c56827ac1ae60e4b0fa587eac10360f1b3a8e8307c180a6d2d06cd87d6c12f60ea7046887e44b90609af35418db042f86452d06298320c3f9e3c5b0bcf5aa0e17da1fed3141829646461628384c98314c1e0675d0ae41c286412720a512ae68a19444c96483843982014949a4bc530568e544b15a17a106dc9dc0c440267250577829d4d0597703877783024141267c504f5835cc15161f4b3a8e880741ade6d2d06cd87d6c127617fb046382f1c11a20cd1384e87e44199208c904249980c1cca0f0904d682114b4596e03a91e82e349d1a0ebf22765980e12760bc719a083bb2b40772030fba953b42f2d7203aa7685e5c2fc263fca101c3b3417c24802ae01c243c1d9a563ca601c5f84900574038fff827fc17fe177f380182afab0071f5b049d8acd29007081f3801c7ffcec7a67fd04828325c2e6e178f064f8297c91ba571cb3fec2fb43ffe63fd064e82a7419ae1f77306e837fac7fb0bed0fff997f41e3a089d0bab825dc85ba0efeb2fec7ffc1b72447d065c99bf412ae0c77072f824bc10de593d06cd87d6c1276528d32468fd5acdfb0c0105049b9f4b6fa0e1104888344417120d17070b85d44d59a0da905ad85d6c3eb608db064d83a6c1b36179b053d8209c194e087b04439ec442f8e618d04ea83754194a09a539be9d4f413d95b7db6be836a4126e4f8cb9bec5fb412720e99048c823641bba095cb6bec28241b261f3707448262412a60b5304d787f3cb27a0da906cd9dd743eb6618d358c8edd2dcfb0da92b3e824dcbdd9567d8600828241c22091106888345c1c2e3c5b05ad85d6c3eb60c9b074d8366c14f60827043d826ecf769447d8600828243ffe44bd0708824441a220b8904ab82104188272bd0bd287e94134a6ebd0ba885fb416b6175b0fad8236c19360e9b06cd85e6c120e0827065d821ec137608870be3986341bda0dd504ea9a2f4102a0d35052a82b642f7a42acb75ec5d442eb608db074d85e6c10f608a70be3837b441ee0e16b95edf2f4817a0d9b0fad85d42f97b175105ad87d6c19360d9b041396cf4de7944bd858b8f01c126e6d3cb45ec5fb4965a0d9b04438289cbd5940bd84dd8221c144e5bacb79ed86342fda0e0704438bdd41baa083d044a56cf62fda09bb04438289cc31a09d506ea82164142a518cb69eda4f491ba4f8cba9ec5fb41b260cc30759826f43e85593d84cd944f2d27b0b370fc783a7cac79513d84438289c8c79413d870c90ac2fc7b0c0106c283a44c4524608bb1ec7dd4780d563da91e93374197d463db0c696c741baa0ba5372682454ec61523d8bb7821ccb87a1f750677570f6f3ba52dd04029bf743e7e0da906dc9dfa482da3af5236699c94989a22013b2e9b874180a0e1eb7eec36a41b726ddd043e9d9741c3e0c05370e888041ace1767064d8366c1d76099b0513989b2dbbb4c4d236688f3475ea45ed36cc92a62f3bb71dd0bd2826a4e1ba0c0eb8eed5c74181e0a05370e837841b727cad195299e62edbb0c010bf687ffc11ca0ce504cf82f7c3fbe72dd86d49a132a5bb4cdd2e6e9f37285bb0b5f37ae5f3762ede462cae6ec5e942ede571ca66ec28241b260dcd05e6836a43eea495d3fae833b291bb17a5386ec2194ea9a4f5cb06ec237c19fe6f5cbfaec371c6136618cb7aec36a4ae394f5d853292e62eebb6d5d044d82a6c945a0c9b074d87e942e8e0dc70563827b41bda096d3aae83ab2dabb3b75185096c72eabb17ed044d87e6c1936085b07838389cebd1495d8bf087dd41b7264ad06e382f1c19360d9b044d96c72ecbb094d04008302465c61fab0435831ac14d60e6b06b985dcc11e60cf307798202c11160bcb04d5827ac1a360ecb065585eac16160d2b050d8332c1d560af31ca8956741d620db1065885e0419ea0f090fe892be41982639d3e4e83c92c73b099306e28391414f2332d06298374c1a25559d84008302413261fff0778833c43e821781049083884402a0dc507228291418a60f09052482ee441361763050987eb418666b4d04e182b0cc85a1fb4be4ec252417e95c9d846383b1c178e17670468833444402709d04448232464a67d2cb84ec28243f121f450514909b41cc95f1db5468366c3eb6093b2e7655c763eea0db90bf09dab496395b1d8600974742fd94b1d860085fb42fc2388106cd8266cba3b09bb04438289ce719751d8400836c4da9a0c310bc082ee41242558ca48edf87418ca0a730639953b4ce997e1d86d49d064d439) (ReplayFast.packedGroup 5 0x54d38600828243ffe50d3072085e2412ae1f5734095434e3ffe0c0527a982f7c2efe08ff250953d4e180217ed0fff9cd4c11ca0ce504cf87f7c1c7e5fe2b9a9d704c2ede17ed06c99e94c17fa0a0307018340c1e3e08732a76826fc2fc21f7513809aab41b36099b2729829bc1972765d3e115394e18020b3905288e7541a814653872a9e872f4a754ed260182efca8994a538fff9cf8c11720cb922298305c3fae0c4f0ba78233c159e09cf248e5114e2fda0d930fff9584c14ba0bfd05018380c1a061f53046987d5c1aee0d9d0fce827fc14de0b2f3d04836a41b36099b04dd82c9cb25a3af5043e9ea4c137e1f751b098edd416b6175b064d83a6c14760a7b043d93a4c1d4a0da5049c8266411b14e93ac498e44c16720d851e808ae82f5270a09066183954f51a0dfd0626839cc1afe589326899ec4c1936361304f68e44c14760c6d33745624e141208a506629f234c2260c9b05ad87eecfc7a08d90fc4826641c762753074d839eaf6270a0926898326c14760a7b059c824e41aa20e5104cc99ba4edd94d13860082d6c3f760dfb07329244c19b2413d05cc5244e18020d6905ac91822c2270a09051d829ec3f122753074882664edd956138fff9884c14ae1fb72d09c2f7c2efe4a13857f93374a9da0cbeb109c7ffca8261fdf2e09d53b43ffe74030bf082afaa8270c0125318300490260e413409c2b5cb4054813860085fb4efc66013847283394133e5fe38b9f9cb741caa79ecbbf1d53b498060b9f23f1c2efc175e0c2f06d492f8e85da6a1cb9f1c363cebc66de305fe85d5c12ee79a2b6f1dd28c10fa55e2baf1c23fcc4c555e386009e78c12826e62bcf1c5fb41b261fff26b1829741c060d03046987d5c13fe08732a768201465c609bf3b2e821ac18d60f1f0bb9823cc2e96094b327187dd49cc617e106dc9fd8c5c122700b271c319414ca1f750bf09fd8c11360c9b075d8216419d27b62bfb1c3004ec3a1f5b06cd826ec110e085924168e802f6c7089b054d8326c1d360b5b073d823448d321f91053782964b6994d638fff9658c12ae08732a7682014c58559638600821cca9da0805366185e5c1c824c02bf31c25041b126e6386bb9c98a9cc70c01043293d741b36099b04dd8221cf3d2602ca531c2504e4c754ed2601836dac4c71fff052b87edc2efe6c63b43185edc169e0ddf05ef87dfc19fe54ed2a515a18e100277a305c08375c149e0ecf2a768253c840664a3067b5de8e3fde67a2abd1d53b41b7d67a3840090e8c19020e81074b953b4172e087335619df0a87470bed2cd183c7414ee0a3f3cd182c3ca9da4203075f5e68ea9da64a2acd1d268c3ede54eca4d1c200418125ca306c083b4413a20cb7070082c04136e74a3355183b5c1d9a78ad24015aa8e193262a306b987eac65c562a384f98202cf4864cc2ae51c33bc3ede64a32b615d28e1e2e44a2aa51c21ccf24564a384399ab0a894708730fff9dc8c15a20cb70bdb821dc1cee54ed04db9080cf8460805076b5dc8e1802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xacd066685d34e4e60da90647827dc1dee1f753d39c5f84b562712d30c6901cae4e70da90fba85f84103e7873065796ac46c263a13389688804c31a5f1cbc39c7e94c766087d065796ac4e25a0bcf2039c30042fda75b33246835a416d258032b028350412ba0d9b0fca8381c110e0895056a58ece6e460c6905e7832bce25a618d3ad9c30042fda648d2c018366c13760b07044385e6412320e1904ae83504122a39e2b759c3b349dd94eb3ac1985fbc3ffe4ab3052b87edc2e9e0ddf2d0952ace1b1e0c012a5982504156e1f773f99953b41b6e6a432401552ce3ffe5f3306ff85f7c3fbe7f3306879194c3ffe740305f082afafe671771356957cce18020da9259983904132e0cd73599953b484061796b599d80cc3fcd4b33860085fb419320db930098200417da5ad32b198359416ca0e9f049f834fc12020a1d066f9b18c19720d250612836bc105e4be305029274c3fed5633a319953b4173d4633b21982fe43f4a0ca504d282814e8666c63065c95e8ca9a60c0f06be9e3b2e8670a232a698323ac8676c63065c953b48fc55833840b83a5c18ae0b572d699bfb2c067080105f687ffcd5a6096506b282d94132e0ab7072783a7c1bbe17df061f834fc12020a1d21d1822e419720ab90692830941b5e082f06d496b4c19be4be324e9c7e941c0a0d7d06a690cb41cd20b8b0bb9830acaa5a0b5504ba85e84ad1a0edead69c395498056ad386008282494a60bf905d285e943f4a0ca504d28363cfcc6) (ReplayFast.packedGroup 2 0x4c78200418121fff35b98360415a20b0905f382f5c166e0cb70bdb821dc1cee17773631822e419720a37041b953b41b5209b7260187dd4199a174d3d395adce16de4eb305c68363c1e2e093704f7823bc2fde1fef1e0387dbc2ede6eb32a769b18c11720cb906928309419de)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 52, 65, 79, 85, 90, 113, 121, 145, 169, 180, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h52, h65, h79, h85, h90, h113, h121, h145, h169, h180, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R2.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b26 b32 b39 b42 b45 b56 b60 b72 b84 b90 b96 b103


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed33Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed33Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L5Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L5Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L5Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main (Packed33Bank.R4.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof) Packed33Bank.L5Proof)
