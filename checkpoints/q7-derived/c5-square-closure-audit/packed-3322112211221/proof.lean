import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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



namespace Packed33.R0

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
  (∀ z ∈ ([(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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

end Packed33.R0


namespace Packed33.R1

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
  (∀ z ∈ ([(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33.R1


namespace Packed33.R2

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
  (∀ z ∈ ([(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33.R2


namespace Packed33.R3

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
  (∀ z ∈ ([(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(41,true,false),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33.R3


namespace Packed33.R4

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
  (∀ z ∈ ([(12,false,true),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33.R3.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33.R4


namespace Packed33.R5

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
  (∀ z ∈ ([(60,true,true),(12,false,true),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(12,false,true),(41,true,true),(48,true,true),(31,false,true),(31,true,true),(59,true,true),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33.R4.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33.R5


namespace Packed33.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114910844559497)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (leaf 84022336846697872777953286)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619751945)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 33538124898317)))))) (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325524299797) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418967) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964745))) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 130306155323533) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 61029271347279) (leaf 52232238784527)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330887) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 65426915254343) (.fork (leaf 65427317907479) (leaf 103366625961301253300994070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415255) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8523833451) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4227389) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff32baa26780e940eca079383ced1e7e0f46c8cb093647ff995ad08dc04a103a301d901dde877a077d646587ff993a514ae0e9f03a883b6c1e540f9a07cd81f501f5487d607d701f600fb2655a2f3e8f9f85750142419d6060a0293193c9123e5eed0267183b81f4c85ae2a3934371b0983b58327c9946c09d284ea427083e19149e65155fe6015002012652a17b7010010f4c89ae04d783e19103685402ed42213899ce0dae0324a1c240c7205224e32a25ec11b4934f928f41d4457b8369d1b5486d6436a036ac1b5c0e1a0380037e80fa2c80c45430231ec27c1a651a6e8cf6067f01af01b2eed6e1ebe975107c3393d40f4c8a6f03e8a22bcca1230c760ea3620b27fc2e9d1b8c9294436a026ac1376072a0815217a50bed547e83a88af706d3b20310da805414d8f21dc450b03d7d2ea24d3c67efa30eaa8fc3c1d16d6099b2fe9362c10dac8dae073d04026984d92a10b5464e543a4e495b271225581d4f916a08028fff3266a20ac0952074503b801de11dec0efb3267a2ba816d40b6b0763233ac149c05090305623f87732305af2dd914c1ffe64c743f123f281f9f91961ffe64ab32612313cc8ca3fea1ffe64be07fb81f8722bd91e0c8b064b0325ab92e01e2d9152c8a887fe0284e3ec8284990f51fb68f1a45b563dc85b5979f41fae0fdb0305601e830703f1c1ffd915e174e8fff323619261179605e6030701d781dee0fc707ff01ff1c8a00f17722a182ac3f6592591e75914ec9268f2e07a3e451b247a1dc01dec0efbc8af0fff324183fdc1ff407e103f1191400f14e45407ff97f65111e3f5a0802e479441503a9c0ec06004723d23058c4703aaec8c83a3ec8ee87e6c8cb0ba77232a2f38189e07fe028498f7d182c0fdb711c1919078d43ffc0892074503a483ad91d740ebf0284e43d87ff991411d4e0770079703efc0fc28fc703f3014271fec1d780c1580121f6d91560c140509c7bf0509c8670509c7cb07f90284e4428284e447828483ffcc88e644831f0a18381d760ef6c88d07f9c88507a0bd830faf03f201ff8c7d83fde1ffe075a077703fbd1fec643343ac81dd80f380fbf03f001fe00ff463df460b63dd8200390b910340f3e03d163e1b200a17700c500629075f01df00fb40fce3212179f47ed42ba819d6641242d502dac0b64078c43fb229380c9086c94366233d80d00067a03470346c76b11adebfa48436029301828191e86c94366233d80d00067a03470346cc808088f0f195eaa03fb22caf07741001c7fa881603ae63e1b1f222ed80ef20faf03f218fb01e2c899b2f3e83f5d16d65fd25e1d21b591b5c0e7a0804d304af3e83f5dc7b88b6a2fe922cacb16a1fc2182d8f7e0800e3e042060182b1efc182b1ef58f671ed4149b1edc33af1d5c33af0bfc33af1964232b1ebc25580e95829619d60fff31e4a11b81dbe07760777a1de8bcfa07724595988e0c7448a4b0ec5040147ff98eed105604a903a283b280ef08ef72f3e83b99c4700ec64525e32c832723ffcc7668cb603fe379f40fd88b2bc74f0fff31d421d640f3807e007f7a3fd8bcfa07ea70c0b7f730bfd8e980a4d8e8ac6568b2b0595179f43f443ffcc72c638b476381e581e768f3f2f3e83cbdc470064630bf8efe820023ffc08120ea6075b23ae80c8c5e7d30bf97a35c4703a3ac7128edfc6590400449b23ffcc66e85aa2763149acc654e32c446f0237c08e20eda0777a1de81df40807024e183b8099c0b6b077521d8957caba81266f32b250a9406c94365210d819ec067c069d035bc0d780d9a036881a141a7c0d6e0773a1148a8ee63440767a275c142c239116ba0b5c8c68025fe46e321b501bb6634e5e7a0ef402ef41939bbdae3454537814e40ecc8cba5de0819a0832caf803b4c30f8b0b4062458350ca786d3a1b590da80dae06e313a80618e0ecf714b876687ff98cb11db40eef43bd03be8bcfa632a6fe92223cbfc21d8a0c8d8ca26f977aa60c8c5e8a020023ffcc496855902ad02ad8156e055c03b801f381f7e07e147e381f98080a040802eb01760099c6311457502d780b22ecee1f6ee2380595983b80f0a87de42d718bb1086c41d44b9a0369d0dac87b1506281b501b5c3fcc06e3038680e4c0dde080483ee9b5de8af703e2362159018854005278231cb0da85584236219a0113d6282126c87c452ae8ea04b10a925702870293cc5288aae02a802a98418a8a16050b85a9d1e9ee29746cd2366d19ec067c068b01a640d5206b60364835a80d7006494325218e40c5c0fba461f189a0163e8624459fa22dc08c20614024081240128c8b3644ad029a816ec054e427e0273d135662a202e8b8ac51b5c0dde1e77e0b68200a2e9d1b9c0df6038301c240e2c0a364291223f9081c056404e5a30180bfc2bee08028e4e4394236ac0db006e6038283728146c88d6421088fe92aba1b2519ed78e61f74cd780804989f9186c624c42a0176755c7c8dae053781b5890b48dc646e521b500db00ddb06fb837fc1c3c176f46f109364312389951b348d9b467b019f01a2c06b60364835a80d700649713402c7d167e88b70483130ed128c8b76023b0b36849b22cf8170d7a3a4aae86c943652365d19ec067c067f034bc0da20d2e06b7036181a6e62546c32830b918bf60da0c9c87b1427201500139eae3e44dd214e6825430f83d8d79f4c4868fff03b881f891f9407dc70bfe0c1b11fa3bb80ff2617fc3030fff311b21de11dee0ee6711c173c876342dac111f7f4a1ffe623103f603f59c2ff796a1ffe622a6ec99886d1e2e87fc45b5e0abb111b88951fd685b22c8260acb0bf9625710b43ffc0ff80ffb07d581fd1c2fe078a42da5ead859d988350c140b57310998299bfa4888f1e350b6b078d01e10aa4e58900267608d87ff83fec1f56078a430517ab50b544cd9266f2ea04b20255272c4801b250d948d97467b019f019fc099a0447834bc1a740d6f035e036680da20d2e069f035b80d800d86069b974281ffe61e6450b9568087b21eb208008fff30e6182f8b0ac04ea4274b54601ed687ac44d583df90f928a6f30e801779137485f8041d820f80c48af70674905d402f516279109d8652c3808400420d027381036842a30e1213640bbc8c7776230fff30d28f7e82002273d085260a9420c81060106c093670d601779138c05f804eb818915ee033a442792151814d42eb967af05d41797a1391185410b14653a311ac2d410011ffe09ab020d027381036884e0214010a80f92e18742f5026bc0f588a6f30ca182907b5c10050c9c8540271a8b8f9bfa8882e46d7023ec0e0c0e6a051b233186374177913748c77214ba16890b104eb61fec60c20fd5091f0527185e50eb2079c03fc5cf287ff985c9176e075c07d781ff8bd4e3fde08008fff30b0a267c09a004d103ca01e581e768f460797a1828099c25360595961f9c1dd7d121ffe615e075b5cf283051641108008936422502258112e0750075303afc1d54d83442c818535131c58af2cb487568267183b81d5e85ae309f333790d9286ca467b019f01a8c06bc06a583618c1a2a0dac21a3a81266f21b250d948d96467b019f019f606bc06cd034f80d54610f3096903a1c2523a7a43be8a16074d37b2d4ad584581d34a95a6c4c18485c23e900966bc0756b07621981df5429e80a8c05586ece038791d2e8756436c03729863c19394722054008048b8f90a7258989e210a8f02a560ec821b107512e680da7436b23a690da80dae050b038681cf41009266f21b250d948d97467b019f019fc0d46035e0352c1b0c0d370274a1384c1a2074e474f21500478176a20b645851bfa54cde4364a1b2919ec067c0350035180d780d9a069f0352c1b0c60c3074d228587f9810093067307511b4e86d4070d01c98c1a2074e7064983282ac411e018cc28f58e692d742074383245c7c85401d3d0a6f2c4c01d591d2eccca44d784f2861f2be483ace0b083aa01dc41f9f82e21ffe0b6b02da01fd116ae584cc15b5ed145b587868327239e80e805862465d22a9899fc3ffc1ddc5fdb1fdf4cf699bd0f17444796116ed1c10011036a14d08855ed1bdd1075ec0090fff03d6230f81fbe86245863a22bc0c280dc646e3a1b501b560df70717837f81c6c0e4704ed0160409f28586453b014e85bfd625519d605260284961307502255d266f21b250d948d97467b019f019fc0d3a06a301af01b3406d1069f0352c1b0c0d373039a8355b0ca87760c9ce029080483c3dc0b4605c03c0a30f8b0ca585a03c023c19194eb0c7465d8a6201b948cba43c13431c0db005420537996584fb0275f026410d883a88af72c2b154601b4ec80c43c023c19a18e0782436a0150414de9b1e5ae42d742750236b80dac25fe46e32371d0da80dab06ed838bc1c6c603503c1219390b0250c72ef6b77a80a6405392ef78780849b214388e6a0c6615f021e010aa428f5239a211d011ec260526750e77473d21cf90da80dae036d037180dac06f020ea173bc787d805c0fb807ec03f501e601d546011bdc14e31428502c98b068044029a2583882d5180350fac5e5b1f3f0509300281dc81fae0eaa2daf072fc19d7797211953b1a08028fff020a020a80892074603a883add1d7607602ff4216a8bfec8aeabcb70eab42d902dac0eb08e8f46758293899bca55d2c2601b310d000d1b1dac5eaa8284979f41d56dfd2467581498111f7e3e165604ce2c28951c90b5c3baa16d57ba20f128b6bbdd10fff03fe03fec1fde5fc01fad06e406ef2377832723ffcbf808c4f032d03afc0ec20efa03bf03d180fb207e603ff03fedbf84850abd0f0b2b0267583087ff97bacbf728751076d83ea9b8341f461ffe5faf42ee02ee81d7c0760077d81f681ff484cebd010fff2fd4a3aec1dec0ff76e0d07f0867597cf40a12040147ff97d41104e0449044d0226c089c04aa03a301d281d4e0eb7440f01044094804a62fbc2291c15540aab075737e38b9e43a3e0c9c852a02940235d1b8c8dc74372237290da80dab06d701b601b9e0e7703730375c0e500ba642e92120016f42224125f5f764525dcf28747a266c1d5c864e446bb22101b8c8dc74372237290da80dab06d701b600a4c060a06ff839dc0dcc0dd7070f01ca009348ba642e92120116f40cba4339017180ce2055843ac2141414de0b57074db6c2c3a643ffcbe805f4a077781de01e777c62be8e877443235b83ae0d17d080f337d0e0b5c3cda1f757b6e0f2807cebdd10fff03a297a0475b410011ffe0a0e02ab02ab8be5e840a040b011241d6c8646029301828b4581d5a1ffe5f25425403b280ee007784323014980c145a2c0ee9040047ff97bd0be36899f026801d280f280f3b43055e8287ff97c581d6e0fab03f0deea8200b7bd91134089b025503a9c1d5c864e429301828142c0a17046b23a6d0e988dc646e521b500db00e77039401749174c8b7a065d230f80cd005c62ed101d618e60553899bd5ee86e0d0fba820023ffc102e040c03a303b68bcfe3bbe1ffe0b2b1f550b2b6f9705260675dd96af7021fa9bdc65ee22e080fdeaf70a2c9c7ef56abaf6257b710fa086462f4307d2867597b61099c060abd1f04ce2f69b79fdbd5c088f1e1f064603055e5c87ff83e780fc007e25eae8133af65429aeece43eed9d828dae038b039780c8d4b460c9c8b6f02dc5ab087ff83a580f3c87a103d217ac90c1405260675979f40f308b6b02d903bfdbb263cdeb06206462f3e97a0c3cc42c9ec5ac3ffc61d8088fbb2d1257bd0b0fff2f3e8fd6860f0307c0fc80baa05d781fc119d65e7d0305018911faed51f06c3a1b15164e5969467b033ec0b540b6b033d01a380d1846c21e2d05b0a8e51a12128d0400440b179f47554100108185e7d0ee5060ab6b90b27b70705ae23b6892aadc1879aad2f0799ae0d07568675814980c15613615d4040047ff8191819d606092c1922678133e04d00268813480e90074a076383b281e4e079403cb01e701e768f3e079f81e881e8c05d90267179741dfc8a4e02d8816460dfce202c41d6162f2d4232a718c1dc81d540f0e43f603b980f3007dc07ed81f401d560f9f04cd979310a156d720a125e38455702858142e0f6643d4a1498bc7e85aa2a95af7dd08d3784aa8e4d895666f21b2519ec0d9a0368d865af0b9787d15561009473ba1cf11cf4873e436a036ac1b5c06da06e301ba80dc206d603780f7dca6ec85ce046d28e44834e046444a3a307a83d01498bc3485aa1ae7de11aa39362555d6b337a0b205e0f42d5154c57beea753738f41606034527faa39362550a4c4cd9266f295740d9286ca46cba33d80cf80cfe0697835180d6406b406b781af00d820d9a03688352c1b0c0d372ef9a40251cf4c068a8474d0842c0141e8bbce1f1a1974866842df2e8752b18ba44256422bc14de4dd85d0f28f52edd83de9bbb884361efbb61583ef806d643d4a94a07b35508c9a545dca03d4b6194b0acd4f142ea02b6c0c380c771e3f02fdd194eccca44e38336865896d66080288af053785e3111b6840e06e32371d9a0e06d406d58ba111c5e0e3602c0cdd88200231988e6888f6047b8ed3d10368b860242015b8117e05a2459fa2c7d0cd20b2f06230a8b90a6856121bbc0dfa038081c382edf1d7eb6e81fc60cf48cfa467b033ec1b0f33e20b28a7c20a9c853e0653a18580c48a18021350fff07efb73b2ec957476ea857450bae0dd6e030501005174e8fff2ebeb760cb208078a5bf501265ab1e37eaaabd0fff2a99a27d8bafc575c0f1537eaaafb0fff2c8201e29ba4c5d0946d3a1b590da80dae06e30372c0dd40ddeba270fff2eb087f487ff938dd13340ddb46ef21e290da80dae071501b581cae41eb4603d90487ff81828baaa85562eacb74740f14d5cb8deb0fff2ea801e29ab411bd6ba8a898607ff9754013341e2a0b5c52772935933640c94864960e7a31d818ee0699467b282c87ff974e8ba6e078a42d7149ac99b229961dac01251120f31021ffe5d1d03c5374c50dd48dd7436a036b81b4f73c61ffe0499424d358d0b9e2a36346d7037190da80ddb191f07c9ae91a1ba920590d620932849a447d823e8ac682e78aa9b125742d701a3919ec06c903252192518ec0c774e9f0509ba1b3a3a4457022ac095884800244092f87ff973c80f1485280f93040145d3b73c51b5c0716071d81c801cae41eb4597114f80bd28ac705ef82be90ae2082e44558e8e91b8c8dc7436a036ad5984182ac8241b901bbc0401446d30d3dd1d5735883ee5ce42e7322aa80a13733e0a125c1fb9850fff0523957108404d5b706d703778b9b60a4b0f15040147ff960e80932dca509350e77473d21b501b5c0e2a036b0395e43343ffcb9868a4702920292cab88420247bf21e29ab6e0dae06ef41eca71c83ffcab8842026adb836b80dc406e406ef01c380e300e37073d170c8b9508c070f91232691af68cfb068f972a524ae07c9432096d6c3fa43ffee5343ffcb94855c50f1531430f930fff2e18121681ed6cfde2e37aed6119ee8cfa433e033ec187c06d20367018910f92864e47ff97178b91286390320831f80fe88cba465d96164653c19391ffe064c464d2eda5182e0e564396236ac0db006fa03840381cb8e68a1a4515031a80ab08cba450b819a02cc41eb208028520451fa219c4e5c3ffc0f92dc582e2f170d10c820c9a5db4a305c1cac872c46d581b600df4070807038286ae2dc15400a82127c74750520451fa246c4e5c10050c9c8fff0cf303dadb86e8c6b0635032e93a820542064d2eda5182e0e564396236ac0db006fa0384038fc0e3c0b2e2e1981fd1b872082e44e5822ac0a44c35911ad0571048d8b4f87ff819310c8207f442d64acd8737b56d439d43ffc36968d9a4367233d819f60699067d035ec9fae3b5807b5a13a509d487c96a75867987bf42abc1554420246d70377a71bd705cb70c87ceb821079403ce16e0d0cf25b826c2322aaaa8b56f60b80e5b772e05a2aaadc256e0d8502420246d7584683272255c129c0656065781e1113365b88433c82958ab8842026adb836b8093286e407258393c174c85d26df616e9d1c5c86d8039d032691694172a76d28c170395239590da80dab07150399c1cde07360200b6f64b7b439cd4fde820b9ad6804328b4b0b4a0c8b09160b95064e448f96e1912ae0a5f029802528129c0656065796f310cf36e22b71084ce2dcd96ed576d2872a472b21b501b560e2a072301c980dd00708072502e990ba4c1cd07c3a17290c820520448dd7c0add3a38a90e2c8e2e436a036b80db00724072781ce80ba4c1cd064d36e242e54100590cc8aff457f21ca91cac8564036a036ac105c87260725575a85d3a369d1b5486d9436a036ac0db40e2a0393039281cb405d25db49219d15fe8ac702f4a15c02e5419047c3c33ac0c156946b6ee04ce2dc1033aedbac1939a5568b6f05d321c991c9e86d406d70369c0e54071690cd0ce7033c8182ad77c2e9d0c9c8fff030701848184c0cb6065b83ae80ef40f3f07d703f1c1ffc0bbf05e301ff10a1204ce2dad03c5d0c140a4b0675d90482c9583582d63b5583235b568344835bc090a168a19d6060a029316cf91c548716471721b501b5c06d806d38376c0dc806ec20f601f01b686855405559035a69e8126509348feb6cdea363831116cbd1b4e86d403750396c18340aff6d99a1550155717e20932849a6af722abab1a56c690c4405540555814a00a544d2a21ac040d5174c8dae05bd837380dd20e5e060d02bfd15fc85642b2581200497c10050c445aff42b2020b9b6120c1a057f365f90ae20a17050b03fad1eb6d54a1edd4cde461f5545872da39791cbe86d406d701b601bb606e403761569424cc188815fe8c1a472da1cb91cbe86d406d581b601c6c06ec02c2a1265093484b20455d54d832736aad16de05b802dd019700eb20776077701e701e7407d407df81f800ff007fa04a58253c19565ab04393239391c9e87286d5701b501b560dae036c0369c0dc00702039501b981bde0705071b01cd01bae071606e5107ada8a005090293164100f12899b2d5b012650934a36345530285c8a4485640563bd2f82aa014a8b2e6a5fe046d21592cdac2e7d155e2e7a0e4c86d406d3c1d4ad35a15640ee00f2e03e7162d4099c41f2215bb0ad91b5c06dc06e70375c0e0c0709038a01c581c760720072b81498165c5a9263af58dd83c2b6375155c0550055301550142c040145d3b69e50ac80ac70417217a517f405fe03e2210050a448432048b93854174c8b7b05bd57d88200a2e9d444e596f457d217c00be454a302ba36215081c0866051b33c5047f41001b4a2899e04cf813401d940f2703ca01e581e7c07a22c5a813380a12052604e7a1a651a6e8cf6067f0365caa20064a462f8f4a0b1a03c7a126cda3d452b814b014b40e9f03b603b6c1e540f9b2c5a9690c1e0e899bb0af0a4e2c26a26180a12054e42d84519ad16a3a981dbe077107cf01f901f9c5a312c21b4959155e19f78d19088f03c3229380a1364120a4c5a16475f01df01df60f4703ed0e2390d928d974366233d819fc0680033d01a381a6e0d1b2c5a961351336078c4284c44d8327365a514bc0a5f029801d401db4076e079583ebc1294094e032b013380a125a0444479641235fc1005174ed9b9455701550142e0a162c8201e11b39659e42cf521b501b4e0e0f0395020b983d6d9eb02f4a2b1c15f484340435028f87c3d66045d3c372c0dd40dee03820399cb342126a08028ba742070159011560aff457d365bd17be59cf436a01ba80e080726073381265b33a05d242d203dd9b37a3e9e0dc00e2f0232166c846b410051c548716471721b501b5c06d806d381b800dc806ec024cb66f1081c7f728e611d2a0802882e42448f87acd8364100f0885281f0f0464424013818497c371d1b56acbeb35c59040f095999436a037181b9606ea06f701c101c540e6718638e8e9093488ab024036675158e0c6e9a130ba7457fb65bda8a0b48a08028da70707838bc0e54598804172159011563a3a46e3a1b911b560dae071b01c58445e4512174ed97a20f5b65f815f48ac702f4a17f817f40a3f1f0f04014433010d022ee236a0e2c8e2e46d701b600dc806ec27030499857d288bc869a933e160f0ba743110889c15fe85e954838c1a828481005174ed92944d3026a80e920ecb040f810480bc40bca026710adda8e48dae02d802d5c1b9c0dd7038301c581cbc0e6a077fa3cdd111e0622060d02bfd15fcd93f455382aac0cf0049a424ca31b80b480518086522dec240564d90aa80a16024ca1690091005d243933552670acf514236e3a3a458302e990e4c86d406ed812b109102eda4497a14a8240410050c9cd8ce2c78211b808e408e603a283bd8099c59040763224bd0dd48dd7436a036b81cee06e408702402416ec0b7a2c5a032e98e600eeb4334133790d928cf606cd0329db20a0ece450bb0c785359a0882d8149ac99b363d60d1c8d1f467b033ec1b0e06c906bd819250c94863113af1392c2ef4100176b05061242b162f440dd63b8099d613608008936444b0225c0eb804ce2a8813b0583e40dae038b0395cb1a00e9a461f16375b1b6877e9af01009a1813c7e2a458a5699e228cf60b8fa1b240a7c4cde0324a4c4c9fac2858aa413a92086c58cb43a2d8b5ac64a3bdac5ad631d08dd62d60800d8b5444783b190b6048562935933641036d0612931a1314130e125763d901a3925f40cf6242f04ce8d71064e4727839e8aa444382787561360b5405b205b581001126cd5274225022581d1c8eaf666f2365919f60d0e043f88cb85379623c7a7c1b251b2e8cf6067f034bc1a6efa7e0a640a6f1de08e97ac4922dac16ce1fa61e1c85b20f1105908cc9064e4299014e00a7204ac465d225b8171e05d145bb25cc87bba11e1d37c149ac404154419dd61b64a7885280f250efe452709c6520128e775fe601b501e3cc1ba46e3010d84b9a88da461f033ec116e06a213fd064e46d3a1b590da80dae070d039e820128efa187c3c7e2c2d0ca78327237781cf40740065d2a8d40a7232d309590c76029f583b8304d8328293584d8200240a909d289af04d73b76826709d4e0ea4156145d2281aaa2b51ca0cf48cff467b01a000d920d7e76b7468c856f07ec459387f18200a2e9d15740abb03f003f281f76d36b0fb905c219b704c804cb04aca96fb4aa29a2c32fc2cd54aa69b541d701d7d057e1195606e16541e6a174e864e46278315c0c580c5a062d819601d7e0efa07a301f640fcc07fe02f002f1c19540cae2c0d03f6d0c120b5e9d8d5662078d35d8d0c1457fd471521c590da80dae03700376c0dc80e4f2c0495c8d09588aae4457040144a39600508644e06446b22ab812d42e9a2f3208d6446da285823255ef0afd089472bf995fb00802903546d701b58adfe20ba0802840e2bf6040d51b5c06d6038956c68507028580f708a4eaeb906222bbc35f6112f6097e02e92393d0e508dae036c039780e720dca046d215500c98306a080284ac46eda1bb91bbc86d406d5836b81b7c0dc6072301c980dd006d602e922e99af80840e021a010c89c0c8afa446b2285ebaf41005091c882e42d25664831102ab80cf2579e436a037180e200726072d8236911b6ce0604bd95ea809588dde46d701b5ab0ac100512d40454045702e7d105c8daa4567836ac15f486e802d2048e8200a369c1bb60e2f2bc6812b1af2a082e4bccd6fa8200a188808684e06457f21b911b5c0e5e1835094704bd825f811b48dc74372237291b560dae036c0391c1cbc072805cfb5df5122e1f3208028622041723068acc62bfe08028aff457f210d0aed686d403930174912fc05a402562123927281bba08028da706ed83898105c84ac6b4d821188c455d65141c0a1603dc2292ebaec2c1845b4182819d605b0532d56b40ba5574146d3a36a90dac86d406d5836b81b8c0e2a03930389c1c7e0dde046d2236dae1804ac423101300169c0b9f42ba02be9160c3f9aadec85510555819e4ae2457232b9881888ae6408da446db2f7dac2886d4072d8c1aab068dc68200a10381fcc8564045582be911b68dc6436a0376c1c4c0e3e02562c9f42ba438a91c568716436a036ac1b5c0ddb072381b901c9e04ac446d2236d97be84c00455817005cfc251c0802d6ff041735c2c11b688ae1fcd0dc646e521b500db00e3e039201ca01fcc8b7b05cfb5ad0169e172a08a808db46e321b501c5e0fe645bd815900b02685208008936481aa65d01b5c0706038481c480e280716072f15a389c3a0ceb0527018280b6056b344a3825685d1056c644178115011b68dca436c01ca00ba48ba642e0825ac0ab08519053d01f09a0c60c66040da19290d92c767467b010a0109e068e06930495d75c41005105cd6bf046d2236d10cc08ae65c30dc646e521b500db00724039401749174c8b7b056782be90ae2172a0802d69d041735a991b8c8dca436a01b601bb607280256217490983582e080288da446db2f7d10cc06d4057d21c988bea2b3e0c44561746e32371d1b9486d406d581b601bb60e470394012b10ba48ba645c75667852382a7c0c1405b0028495a091b94d67d436c01ca0174c8b7b1fcd0622046d2236dac28c863183504014311037191b8e8dca436a036ac0db00ddb072381ca0095885d245d322e381fdcd66704172ef250a520a46460d48818200a10380ae80afa42b205c08200a1888ac8485540555814a80a500a56081aa36b80dac0dce03748375c0e2c0e5e060d02bfd15fcd64b0497aba20084812020802843404172211811b68dca436c01ca09dda174aac208aae033c9588dac58049a6b1a08d8d1b8c86e4436a036b81bb6323e0f990da7436b21b501b5c0dc606ef02369a880236e0dd48dd7436a036b80dc808da446db381812f65e660c44049943752375d0dd886d406d701b601b4e06e407170397c11b488db460d0100515fe8afe4423434aaae90193019d7582a0da80e0f029007ccaaf2818280932849a6af703f99080286222af8a376d0ddc86d406d5837181c540e5b03980389c46c68a17060d0186815fcc341021a0574aaf3a28380a4d57b21b4e90c6867741ec187501f091fdc8b578e954d2a17442e8d831101ba91bae86ec436a036b80db00ddb0727838b81cbe05d245d32306815fe8fe645bd82c1822f412b20e728e765753236b80db40e4f06ed2e9787ff83fec1d6c0eef0293033aead0556c424cc2e9d1b4e86d9586821b500db40e2a072d0eda415fe8afe4563818042f4c1ba90dd886d4036c01ca81c5d219a0802d5a50417222acab44049a437521bb10da806d80395038b88f6410050864090e9c1f08ab023e118987ff954d81ed6d5431a2323ffc142e07ac6aa7adfa808028ba747ff83f7daafa04996aaf21ba91bac86ec42b8015c40da80dab036c017a51b4e0e2f071b038b8158e082e42c0888bc115616160910048a2ab921b501b4e06e006ed954d408c830ea26ab08d686e301ba81c54071a024d355951b5486d646d5836b80dc20dde02324e0f8200ac3a9105c8ddf421081b600e3247b2174e8499437521bb10da806d806d3838e81c7c0e2e231622cb815f48b4f42f8a5f487ff955283fa410051b4e0ddb79ef0c3eaa8f0464436a06e0a3981337978fc4cd99e890fff02d513364aa6e0fd642da01fd1187c4cde450b81eb178fd3d12aa613b1a13ed54ce0910048a2f330fff050b0f6b85af552e822002c9a18d43c39aa56d47544410646283d10581154d41320b24413c29500875ca5cd4d9e0ba48b7a32b10b2a59130699469b233d819f606bc036285d502ef413a9a9d613a61b5d080a0c8c05092a87acfd00fe0cdaba98d550945959542ca98c1fca155c5407201354822a79a2aac155c1009473ba39e90da80dae037501b58a9f2859026bc14e780b603c3e16563fcc26bc14e781eced0e81e1f54d40595d4ec820021779135e2773421484e482d854ea9dbc0400aa63153890daca75306d70ed2d61908554a8e907d10787b1ad1a9908e2a438b238b90da80dae036c0376c619086ec02aa310782c8153180b6047304787a9d4ca9908e2a438b21b501b5c0ddb840350c2232384018200a2e9d856ec2b660f90f0001b5c06dc06e701c581c760720286022cb8154c0554050b13c7c7696d4a302f4a889d17f40bfb02b202d3d105c848c021913854174c8b7a05bd82c18225e235a08028ba74327217c017be05f102f902be90ae2082e4455907d1084c8b7a05bd844bc11fe88d65e9da6a9d171c4f6042e921908b85c2e9d0bd40c2b04d7817a50c48a227436222afdcdd42caca8ee0ee7615bb07c81b5c071602d8143010ec485549e3f0aae2a2910098555bd3c836b306aa9725494519ce0551055582ab8201286790677039dd0e788e7a439f21b501b560dae036d037180dd40e2a072d81c200dac0e570378150190b2005922a2ab3b1a968d51450ec853d326bc0ee78284d44fa9dc8ba7aa1fa3ca80f400f47276301e6190be0f1f69d58236d11b4852629d4a5e6d093284b25d19542c421b150e4a86ecec620ea0fdaa763107507ebd3b1883a83df707cf83c390a4c4848666c949aca0c254210f8d540726bc11a5c0fa20f0f4527150919d025d52149d502e9d8c4d780fd15419492ba1a39438c8cf6034c81b24a5aa13a6174ed277024a3073d0c92864a424081a650c720cf602912366813943aea9c854d7811c881f44532c3d9e9af01fcaa7d086280314819440ca4077c07a383f3817560c9f064721b2519ec067a034714fac9d8c052607ed30750a73c0b2b11c881e311ede92570507d277828505d8c43af4b260800893669e8a237811be0471025081d901dbe077904038203809383d1e421b14f4d0a1453d403b134e9696bc263a940d3b1883a81dcaa7748c1e060f832980f4007e40623a361d0d8a8cf6067d819e80d1c068c069b023289d8c0fd760ea14e781e2c8a4e0284c6c28284d3b882f80c6ea9c714e5ca766cec61eaed2d1a9d433b180f308b2b242f83c7d458c05268691088f02930a65877fd4e8983a84e9fa7490526831b3df729cc0f0ea9cea247c9d8c53764595c712a9cc13b181e1c8b2b26bc0f0f852752af879503e6ca70c4ec60783a3e7d149c0b2b242fd0d5a9be23ca81f3653860783a2638149c52b1a51b5380024d2e44083d852e9023a3a68821b0f0e81f3e8526a611536a421b14dc810fe5373297281e601e1cb23e0f8d52a02159040145d3a2ae815760fbb69b58be503ee42c9e156d4d50827852a1020021199117608be210994d5d19ec0d8703132bab10c380d9f42ef21a0082e20690a68d0400433d01a3a9a34100119d40a9b0da5ad2281b348d9f467b01a000d0c06900233222ec117c526e1037054ca6710a9a054d94c7015361b4b46cd21b3919ec0cfb067d01a180d5d4c7a0800c29520cb304cca63c86ae46af2357d0d62af01467b019f019f60680069781af01a5c06c5034e03139a63e85d402f6013a110ae1392438ec4fe0af4d2bf0af30400449b224ec1f3ebd75297d94c0519ec067a295e34bc91a6c869c467d81a001a1c06b10467220e82bd507843e8cf5d4a5503f702678d303a0f087f082ef34a20324c1a100d0c06990357023396216229e433452f2433d233d80d3206ae0275215e5135f4a2e0800d2bc440da34d90d388cfb0340034380d628b6a14940f86481407baa18a1763a170431d86d3a8841283486d404bf390c88ee811008628176320b1b0900847c424c36970edf1e1d077283252192517b605fa0bbd040145d3a188815740abb02f08179090c01f720d9286ca46cb233d80cf80cfb06c3034380d8a4209a56504004467349bc2334100109d484e9695aa343919f60d5f7ad90400446730c64233430b862741aa5868b4a6299b224a7293590792361507f57800eda6a540875e0cf48cff467b01a000d5c0d8706bf33faa19c9763833d233e919feaf1d467b033ec0d000d875e5106a943552355919ec0cfb067f019e80d180d0f024a34a14495424d914b4876e0bbcc1b845fb173f85f7017e87678189a080088ce4233220dcb0542938a4d6249a0e1c0e4f0870217490c9cc1d148a0219c9254c1b251b2e86cc467b033f80d00067a069bc3cc841d4197849b225190b2441be1a2c8d1b5478033d80d0006cc03252a345416424d912548494423b01208128c868e467b01b24279e064942ef22fb892a41005174e8aba055d82be83ee41005174e88ca276314651082c09a7026a026a80ec80f2a03d003d1c103e041202f102f280f308b2b029301424a36c0eff444794888769230c855fe836b81b9c0714038b039780e72522d42940f268bcdabb695d1004804287018880f228f26448b0616818350a5a0aa00aa602aa02858142e0f1f43c73475d0800d1e9426b02998a3e80f2668f31482519ec0682034c81a784ee684ea427102718a3f2110a0800867a06a30a3d4a3f08d4b4353219f019f6069a069f89dcd09d484e204e30206d9c8c177a0a208474024d28309102c1af10d7c8d7e467b033f80d00069906a501a9019fe51e509d5079150ea23c99121f476608008f26547a94765121e51da426b029984ee6851042713b2490530791824ca5d8051f433ac99b251cb4362a33ec1b2c0649431c83c99630c8916266f0f378311030f80f34862460f910add0c2c0dae06eb81be00e0c0714038b0397818344f44057f219290ae8862e06334d18848f921e4a3628a1614cb0f1f832733364532c3b58283083c7d1e4c854028cb81e6984ac42b74503236b8118e06e90384828fd147cabf602473217c1974ad081eac09ab42ac4a31d149e50a70f23093668c5212841dbe077903be01dc9165605260284cd258200a2e9d9e1c50f1455d02aec0abc0abe07cd81f900820082602f0817907aba07dc688401e19149606220284921e4a22819f9421b144251b5c0716072f015f1183487090390039a80e725165429487c583e2a19390c440fbb643090958236e511f07df32b340f64a60242a0144c40f788a6f029c81ea1a2880cba473ba1cf11cf6873e436a036ac0db006da070d039981bf606f00bb7a2518334031f80c988a2a0e36a28fd0a40896e05c781384090205d24274a1c990d3286d4067b09d65186d383a0a1c0478289321b501bb604ac4463811b1228484d610e34862838501c680e4c494a02e92e735568644820c9cae8a4320824681696864c42562171822bcbd3806650638850b0285c0f6487a86884a36b80e2c0afa421b138e911df24f6856e3eee111e0afa4cfca38a91c568716471721550142e06d406d5836b80db00ddb073b836fc0dc80e4f087021bb00ba4849a44b39b6fa832a291c0aa80a9f2845a2cac19d650952873d0d2a7ef106da86f81424a1b4c1d4444789d4c1e0ebbc91f4d0528052783c1d0f748478665b30c846d701b580e2c50c00fa30f5f4ef513f78313542f4a19ac1d44447907c8787cc3211b5c06d6038b143008eba3c3ea1880f06452787828294014a83dcc3e390a503c3e0802cd2c678cc8248200a1424a13c30c855fe836b80dac28c7666c8a65876b050612853942b19880d0a244273c4ca84bb34a890488b7a26a085d282003392809b004d91dbb04e9a62032b580bbc84d9a12f043620ea29d4c83e4509763b38ec5a38fc3e39149e3dee194c05090baa21b159d020cfb078b236580a542a0a1eff0f9f07eb833aca1080509283daa65a827c10d8a0fe0f66450785cd283dc27d80a124cd9283c83c390a501f1a123e4e812833a36b80dac507242c8505a8200a19390fd0cdbb08db9409d0da8072605d32174916f540b6a0b485909e1f05260284d048867d2432e6e941af11af68cf6067d834580d320d1f8d850c4e431330c7d0c380cf6068b01a648d8484ea468fa17b16f043d990fd08a169d4907c6675b07e8865d2185982a5404c1f3e0fd70675933646b9e0401432734079123e3b58261e8a6589090d0122277a1fa19b7611b7130122a78a04e86d4039301749174c8cce261f32e2508400b8e02e31381065d410051bb604ac4463811b1115608af0417210c64a3c3c390fd0c1f2215baf7dc1b5c3cfa4553046c91156103a0f8d0b2ba01b06d646d71074522808a87495f4ff4421b0223c83a886d660f909d4c1b5c4fff460f0307c194c0f164675c79883e8833ac9ff6a9961e1f0f0f47b3a1fb9142c3bc948a021501257c24d99fa6852c052d0296c0a5c07d60675913c113ec4fd667ef077a80c48861403e8b13b126f64fdf5dac210e6271539466c44361d0d8a8cf6067d819e80d780d361dac1f7c8783b03119e3e1f4619d64fcc4baa33a041e2cc0c4678f87f0a66c8100108028ba767a713eb889de078147b3aed60780041f2215b30add1b5c4856036e01c581036884e0417215901156222702f4a17a80be44ce70213211d242a41939532c0f0f5e0010ad9856ec51e061f036b80f00bc7e038b038ec0e400b2e27a2019290c92ccde0317018c418cc063903c433c450f04861427a8233d80d320d7f27c4a19a09ef28aa6029c8aff465d41001194e8d9b436726c990cf80cfb0364035ec18f4c65413b9a106813bc081b42301313849b219a00cd4063a09a403c1924dc05de46bd235ed0cf80cfb03508356c1ad40d6627b022e380958895a04a3211842040975242710adf85d3a1749169c8b4b4393239391236091a05fd82bd80da80dab0bcc817a51c5e0e3623970d9a1d95474ca06222858142e4f1f07b3a1ea9187c3c7e2797819290d9286ca46cb2365d458c8cf6033e033ec19fc06a0035e036680d8006c5069b87df18ca80ca7431229dcd0a7d393278fc06311d3831c450dd48dd7483621b501b5c05c106ed91d3119ec0d8723ac907fc3f7507c8856e8dae06e70375c0e2d1c0216f60b060455846dc86962bea128e0b7b270a8ba68973964593030ca7a15b87e88314018a40ca40fce07ed22cac9dde4edc421b014249daa8a1703d7214981f2e8ceb064721b250d948cf6033e019e81a963b5803c633b5c1bae1028024d21f0508e91bde148e05099dd7097e02d2091e8675832390d928d974366233d819fc0680033d01a381a6e0d1b236101e310a503e5e0a124ed5450b883199d801eba1b5c42b70fe50ceb0647214980d928d974366233d819fc0680033d01a381a6e0d1b23611072c3c642ba89d3e8628075f01df275942caa15bc100119d60526064721b251b2e8cf6067f019e81a6e7aca165411b2615ba22adb6e414980a120ceb032521b251b2e8cf6067f019e81a6e06b010f1010010b233a8a165441f28cdb310b23cf881b859529f0a72ba3078183e075c03bc82ea8175e0509273913a4143c4867a467b0361c0b22312a9cf88a9a0baa2361d0d8a8cf6067d819e81a5e0d3606af8164427a8c79f20bb040086c3a1b1519ec0cfb033d487c82002164418948d874362a33d819f6067a069b0357deb6d39990a900a9a02c8831291b0e86c5467b033ec41888d3606afb10b8baa2361d0d8a8cf6067d819e81a6c0d5f10f1016440af4ce584547015850624c42c8f8c3ffc9c620eb6077783ea80a133916138c04e202ef332082ad01af2188cf43253ca49521a6ea80b467f018c1110c106080d5371d153405919c4d0699469b233d819f606bc036289d785218177a909d21661ffe05290f930997026484ac836b287dd1b5c094747d104ce2712216401654415f077381f449c5005099bdb0a97054d0bc989a95386e9c3c0756077381f440a120ceb9aab05269bf92ea85747103582bca15a85f9e8b1726a511e360c541c990e5086d4036c0376c1b94483d09590936434703668128c8ca7423b018589bfc18920802843222bf0e77473da1cf90da806d8036d4dd58362a4721e83d1da00802cddb26eb211b808e408e6076d937c519ce05099b8d4dec445783b390a11371e9a9737ae9bd405099a71043626f00236d0dc88dae06eb937890a13350a125e04411d8d0a0e050b01da143c485912121074603a8814266e3c2de80c30161a0a13372a0e34071903784805833d233fd19ec06800364835f80c94abe826a14dc543bb01f509a9934e299ad346e9b0c8a5703b603ca81f360fae03ec936b59b604cb31e0f0401445702dec174c872865b521b6008400dca04172217c2364247c7beeccc483e5059126d4a2ab89af040269b3a0f07666210add1b5c4da242940f869e7d22a98236488ab081d0f868327332f09b244d2a26bc120910ba48b7a065d21718992e3e9a142c21dc47afa77a808823d7526c4227180bbc8c2b9aa904e9506193bfa6a92339c15560aae0677019e09ada843626be23b6a66b535c09ae2cd78476fcd55873ba1cf92e7a86d4036d037180de120729adf335a0ec935320ef40efa2013064e669c21d901db40edf03bd03be819748e77473d21cf90da80dae036d037180dd406d60378135657bef355e2e7ac1a723b6076288bb049a82c8af94861f088c1ebe533dd9a844d4e476d4d4ca6a223b7c0b222f2610f1305cc19feaf1d434001870f88d33690ec93496997933820c9cc66d065d217183da4f7dd883c13a509d490a504e34c82a67ca6d2d1b3486ce467b033ec0d5c0cfa06bd816440af2c1695e3708db4ba04824839321ca10da806d806e54be58200224d911bc08df023881de81df40807040701271e77416448ed24ca65faf040145d3b3449134c09aa028c079185d3a19397bee43dd424d2316c0bc007c2447d826fc28c533803f4422b811b68dc646e3a1b501b560e2f0388838d80b020ba745bd822b890ca67ea0b23058e0d9c6c3e0b2306360d928d97467b033f80d787df6080086c946cbb339c19ec0cfe040da1af01a6e06b0906706c946cba33d819fc06bc069b923642ef5331019d71de60c9486495dada317dd89529e10f15335419fe93083e2505915df5067a467fa33d80d000d870364835f80c92864a53af02f58969c193953ca0ca759eba17040cd0b9da1e0ec1a945b3833d819d60fa6435e0a42ddadc247c98fe8e9f03b603c9c1f3407d603ec03e7d19d6059102209328d19ec067a035e132980bbcc16949d881ac195c64f520ba8056a20da8579820021ab81b0e057a42bcb1e7c0c4c93b102b081628162e416f103705690220815e50d5c8d5f435821ac519ec0cfb067f01a000cf406bc0362834680d3841cf4274a2a6c0c4cbf70438f040044d7026bc823d31e51e7c07a20797a164419d706fe98c885da05db01d700ef20baf032803f5d19d63bbb0baa2361d0d8a8cf6067d819e81b1e068c06cb048e42e96192698c08ebe20afa1644755531390bb8077c07ed21001126c8ceb1c4724c040d9286cc49e2a33d80d00067a03470346c24af1df695764ae107db81dc80fa007ea03f603f6c0f300ee603ee033ac987a4c2a0fd1040064354ae7a42b4aeb850b12f82424423691b8c8dca436a01b601bb60dea0392039dc1c3c072802e8b30b00958ba652ed904c104bf17eea5e1a10d897d40b6e4200a2e9d0c9ccbe145cb02de816f64bff4207022ac2e7a08db465d237191b8e8668036a036ac45de0ddb06f5038bc0e540e360256216040a8821e607b32231c09848b4613aca30d8187e062442f4a18501596161697ea86d406e30236911b68b0625fb120304bfd2f82118f2f820802864e46d38376c1bd40e7725ef820b909588cba424610af8390a1c890da80dae03720236911b688ab04574bdfa5ef087987b34b9ac200c10050c9cad7411c88a7c10ba28dae05c7017180dac0712065d297f91b8c8dc7436a036ac1bb60e2f0379038d81cfe04ac42c091ddd115c4ba033f504014327321212e68485625c4b2e085ae8239114f8236b80dac0712072b897f91b8c8dc7436a036ac1bb60dea071781bc81c6c0e7f02c092e788eee85d1445582e380b8c05844256232e908480a77096d0ba7432722e5816f40b7b065d212b1150e096e0463813090902048c05a304be85eda9217461f833d80bd286bc964f07e952ae8495c8d82a030068da8761dadd2d3496e84aeb46d3a1b590da80dae038801c680e4c0e7e06ef01c601cf51dde080288ab0210020fc96a64b6a02e8a2e380b8c4b680959072649c98e4e832732d710da80e2f073b8160419748584453b81c71096c86d81bcf064e437881c68900884b6438ca29dc0db00e7b19750ddb46efa1b500db0071a038c91cc8200a1939172c0b7a05bd92c99118e08c60467812b11bb686ee46ef2377d0de086d406d5836b80db006da038d03a1c0dac0719039f020b90b020cba4210016150cd00a87030a08bbc0c488c360673219083e3417a82ef52c2d0802864e44558108008d88dc646e3a1b501b560ddb06f5038bc1cee0e36025621604197485854543019a00c2804c2517782d180c488c364eb3064e6575a369d1b5486d6436a036ac1b5c0dc6038801c681bd60dde06fd01c601cf441470256213b0197487a944b702a187a8286680261230d809023c7e09788329d25c0485e080084014417221381036867a467ba4c21f51c33f817ac888695ae843a021f12b6895960400653c081b8200210307a111de695972b32120e09c70274a1a651a6e8cf6067f01a381a344bbe9101249619d71db219d6059183ad0400449b2103011bc08df1e840f41d1a2c8d1b5478033d80d0006bc036611f68200224d916cc4ab142060237811be07724f8401645e85c10019538855a055b03edd0fbccaa5492ba1a3919ec06ae02c88aee8220824d90af086ae4358233d819fc068e068d41d3849b325fd086c4a7f450b0285c088207a947b32ed6110f604390f8d219e919f48cff467b033ec0d00069e03548361c1a3e06ce06bf0495c36963bb4449b9fa3a53ea11043e8529e894deca790fb90ee6491ca19e919f48cff467b033ec0d000d870367035fa4c5d260094d804410fd1044103f603f6c0f3007e96532a14a43e341005174e864e6502a2138081c4a20046d237191b8e86e446e521b501b560dae036c0ed6110f60ddb06f5038bc0e480e770379038580e220e36039c838780e50067a467d233fd0b020cf6067d81a001a2c069e03548361c1a3e06ce06bf0495c369607c665161262891888ace42f882fa817ce0c9742c3231f8baf422b8115e04ac43d4a25b80a8209171dda015612fdc0f6656c5ab43849b2231808c40f665dac221ec3e349fa3433d233e9126e095a0262833d819f604ac5daa81a780d520d8703670376d369606d41dda0371846361ea62e7a04015dac221ec0872067a467d233fd19ec0cfb034001a101a2c0691034f01aa40d6c0d87068f81b381afc12570da581f199368c9dc436a0371811b688ab0457022bc105c87a9436b236b81bbc29f0025623d9912dceed208028ba746d381b801b9e0ddb037c8383c0e540e860417222ac11b68dc74372237291b560dae036c01bc80e72072824c512311157e0acb02f4a17d80bbcc17164dda80a9118e123a1ecc84644fd1a25ec098004760fe505d18200a2e9d11b48dc646e3a37290da80dab036c0369c1bb60dff039201ca80de40e1e0394020b91156498a02ac323110a640acb02a7217a50bec05de60b8b263c1ecc8c3e029f07e8d0c488ca7423b133d83272b62c139448471975059185050936454f015040958895a05bd82519096c8906023a0926822087ea8200a193992c2495a45b7816e00b740eee079d01f800fd48fe742e8b1e288f3c49330393239390da80dab06d3838d81fbcc9554427015b0105c8578445582afc2c2410010fa08fa763cf11e2892aa84029005495343f623fad925a49335bd90400641e081ba42b9250c928ac94b077583cdc1fdc0fbe921949350801064e45bd01998583c37dc1bff1d7e1fb607dc92730a16050b91e28927607b447ab247c555511f2a8f3c480241730400649523b991dd6c79e2496081b835721ac119ec0cfe03470346a35bc80e1ea5416445e4d1e7e92188798479bb1e288f3d200a126c91f1503d833ec1a3e06aa03628495c0928892a448310671128c867a467fa12b819ec068002a721a641afc04e942752271813f4a3f68f1404004200b20440fd2c79e24380206d0f8c87e84427014a4911e0f6642a0122c98ef884014455810809188046c4463923510da806fe070d01c680ab0c8ed46d7480785d3a1ba41c0c0709072b81238405405e942f5123600f52c7ab23e531add098a068e4f90833d80bbc869904e384e98537847cd14340501147d0ba746e78376c1c1e072a0247012b14054095a02f4a7c840bd405de44e3813a5271c73ca0c9c8dc646e3a1b501b560e2f073b838d80b02058542c22185019960b960312232e9186c0c7e4eb3040145d3a19392e7a488c14f82b5c85ae82d8b171f220b94bfc8dae065d2b8e111560dc646e3a1b701b9c0e57063f014e814de06d406d589b2911fe0e2f071b01cc41394058108f305e382f4c81ec23e290028d6f0da7436b21b501b5c0dc614f80236d115e82e6155c100960d0046c84350afea41621528098a3d653f17068e0346034da36142a6c36968d9a4367233d819f60d16034c833ea0e7c361d0d8a8cf6067d81a380d191ade9028064a6423064985b53bc39db4c1eb856722f9c2c3414a43e64495d45e422b888e430682be41005174e8622039e2b205fe6428592ff481ec3f104eca19d608ef09e2819290c620c5f14f284ed00bbc86bc46bda33d819f60d16068f93b28b9a0f66861f85068200231dc18ec282c53a7833d824ae0d16034c93dc845708d6a40ca495d0d1c8d1f467b033ec0d3206ae06bd810012e9c04ea4274a1779107c0bf60af10400449b281ec0928892a4483020ec11d50852174c93a2439321ca10da806d806ed8372811b488db4231127c8200216447a0a2f2613a8857a820024f151076a0fe8ff6898702628495d8ffc42ba1b4e86d6436a036b80e340dde038c012b116f6058133f50400440db1fed24ae868e467b01aba3cfc10018f9447e6468b2345d1a348cf6033e033f80cf406bc0697034dc0d60081b4275213a574c0042e04dd215802bc41001126c892a424a211e008ec1f5c23d90eead103690ae467b019f909740696034c835380d5206b6067f0153909d48d6b0537226e90b2c0c6702b014558200224d98f56092a424a211d88f643bab440da42b919ec0cff425d01a640d520d8703400153909d48d7e0278829ac135e3d970c490400449b22168090404e944a32777834cc10011a2c8d1a467b033f80cf406bc069b8206d09d484e944d7bb7582c8b0b3833d233e919ec0cfb068b0347e35bc1001126c86245ddd8361d0d8a8cf6067d819e80d1c068c2535057942c5015a97e7c1001126c8a9b0da5a36690d9c8d9f467b033ec0d000d16067d01a4094d44a6024a41121105c902c0dbd059123b4c348832721745171c05c602c0812b1197499fa453b8481c5675067024a51da40c928591827b05915d6b059182bf06c94366297c519ec068004c3819e81a36aa9a09d8281a0aa91c0261908dae06eb918b638942858142e0f67461f01ea90c48bc7e061591d3119ec06c91dadaec48324c366823a2cf5e0800bb164364a1b2919ec067c033d035180d780d4b239a8836d524c84d9026c017792134221e040da31dc15bc4eb60a191936144c8512426c8ce982ef43ffc738e8b571da5a3cdc1f7c0eeb03ac01fd11fd60fe707f703e9c1336471f1e1d11bea38f507c83f7410051f1e8528024d212658e248489055702a98105c842108d907eea34bc1d9829501269093288fb047d0ca510da80dc606e581c401c540726237f236b80dac23635d3f22ab8154d0fd21bbc0e7a20f62402619dc375d1b5c42b70fdd0a66026b0a2787ff9057c8ddcc6645ce3a2d5c6bb61fd21ffe46eb21a187f4a35a210d8099c46e6575aba94a35b10d21494e41e40364a36591b2e86cc467b033ec19fc0680033d01af00d8a06b0068d81899189caeb723632223c1dcc0eab03ee01e600fd087d003f501fb01fb641f27bef46c1636103a3c1d8d1afe24af073e0fd2c6b71e1d0786077f81e101e2e0f1a03c483c3d83e5075224aeee16738e888f769746b1235830d0c775d0d0c3ac51a49458c43485d4a0e71d16ae0b5e1da5a3cdc1f7c0feb07f383fb81f4e099b234f22ab88a801fba61908dae036b0375c0e2c469722c0c6588555840252f368499573c0e77a34830d0c7df51a3986863cde8cb604ce8d0d064e46ef0393c20e68b6f02dc0b9ea34230d0c7d3d1a0986863fba8cfe467261a18feb832722dbc0b700fe747b522e7d87b20726439423d5d0da806d806d3a750881e236b80e2c46691ce3c664a281aaa804bfcc3425ce30aea2331840248c5043430fdd2eb586910e775fe601b500f688f6746e310f64618e3d2a142c20db61ec87b4916310d2116ae464a0fdd0400427102718103685de441b018c5df9c319814cc04d60a23040163172155072204638424501220105ca42502562376d0ddc86d406d581ba80dd00e271d3d049a8327212652eba86ea46eba17180da80dae065d2376de915075d0a503e3a08028ba7457faf11c57f41001126cc617446f0237c08e204a1076d01dd8100e080e024e1150079dc85b003b12c2760ebc19398a5045a344ab8295c14be053104a502538195e078462e4917900f60a2c621a422d5c1f4ec5fd436a038e81c7c072a0597107ad8a7d17d21b8c072605d3217490b8316c21b8c07261d1d22c185d341005174e85e9456382be9187c056802b881899105c8d874362a20bc19ec0cfb17bf11f1850b097f91b8c8dca436a01b600df20dff071d038f80e48072a0399038780e500b2e20f5b067d0ba4852802e5218888a7c06200282a281d118c139a1b4e8daa436a036ac1b8c0dcb0375038680e4c0e4a05d3217490b8245b003d822858833eba3a4295022ac160c048002e522be90b4824be187c062646c3a33d80d6406b402c0016310b1c8568045b82be9160c235a0c9cc536229b915008b348da760f921b5016deaa0e8b020789215bb0ad97800451e15fe836b80f008e3b039010f64165c078862c301e054bfcc50356ba091a88dbc1005174e9ee81ebc3103e1d751529458c434845ab91580856ec2b65e001147883b28dae0294014a81c760720059701ee5126c8c661e91a3d2d1f1e8a6622b2217500c743a395cc0224dd94fc2e9d8a7c05e942f541038200a2e9d0c9c8b6f02dc83f9d174c8726439421b500db00e3e03950372883d6ba3a629f022ac0bd2882e4563815c457d419398a888b6f07b522e99343297fa83b2855202941140c7af42a980aa9137208028ba75113a2fec17f4056418440b4fa1e0c31d849b214b00a5c07d40465114788352bb2943d3233d819fc406a035e01b1a0275148c8a42c1f2452b8bad61a4c1f5228fc88bc583d146914ae05b08a0108af050b8e8e97fa714160b61144a0d5286aa467b033ec0cf4068c069b41cf849b314010a580a5a0297113dd0aa80552228183d7d8a0807a65863b139c8dbd01aa277497f95146ae88236f434960dc907900d9286cc467b01a000cf40d1b889b09364296029680a5c44ec6035113b81ebe8a165abd44e5421cc4dd90ee01e99115e3fd30889a251c5d104cea80d444dd5dac221ec19fea0d2434002718f88cf748836c10018930855a02ae03efc1f8c0fc707e5907c8856ec2b65e00036b80db806e906eb81c500e2c0e3b0390033ac0a4c0b2e224e01e150b6020c544fb112ac893c840145d3b12e4105c857188070ba7445581590445e222720fa217a516ec05f20213230f808e8062648de0b368200b1279893e082e445581590445e41f445bd846dc11ac897b354f091b0f8907de517b106d824ca126974f4103a0f8943cb223e218a00c520ebe03be01fe883e442b746d7037381bae0716067581498191e86c946cba1b3119ec0cfe0340019e80d1c0d37068d9113487e81e3208008401449b3119088c688de046f811c40eec077904038203809383d1d60f910add1b5c06e906eb81c500e2c39b542d80ea443b141d720afd112d183c0c1f03fc0312983e442b746c3a1b151b5c0cf6067d837381bae0716033d01a380d180d3602931113487e83c5a24ae05b0839f064e621522dbc0b740ba64393239391c9e86d406d5836b81b4e0e3606eb833ac0a4c4439050b0f6a8200a8b18142e0f574f7410eb93e340789424cb0d2116ae0fe74245020b911570bc283e442b7615b2f0001b5c0dce06eb81c581c760720059710f9d458c0ceb029310d2408028ba744650285c87e807804f7410eb987b23d7843c42361d0d8a8cf6067d81ac80d680d0602c011000105c857121fa82be9169e8ac74be9040045d3a20bc0ac8044251138213c085405e942f50426858dc246c783410050932849a48d9222b81156082e4240210d065288afa436a02c19541c33ac142c20db429310ce487b207b461ee81e0524af0f520802849948d921228b9acea0416ae0c4e430b030ad991d0d250b6006c94366306e419ec0680033d0346e0e7c2e9d0c9c860e030903098196c0eba03bd03ff8870b0ef623b410c2215310871173c285c142c0f5b47b727ba0218810c221d727c681e2ec3ab46d701b5819d6432e7af11b260da58f5e9eb5410010802893646ef0393c174c85d245bb02dec0b8204ac44b7025f822f48946424ca227811560a6a061f01ba90da80da70417221381036847a04d710e2515361b4b4258a366919ec1a462cae861606158f495cc0410010802893642a602a680a920a4b029203c5d0f808f964814236b80dc80dde072782e990ba48b7605bd812b112dc04c004bf012650dd486d406d38285c142c08d647ada3db9113c08ab0f74043102184082e5ebc22519109c3b44423d081b84bd84648200a1ba91bae86d406d70376c0dc808db446d222b8115640720802a2b2046d22198417416c00c948c5f0318b323867b019e8902c2d5dd7cc2dec5d3412698660b0ea46efa1b600e3216060ba4897e4421068e468fa1a4119ec0cfb03400361c1af60d9f5d5b04996193049aa194236b81bae0499424d30c9a193d081475023fae0802848a1875220b91bb685640210be5c835e0366975650c2543aec29d85190ceb862f041c042b881b829310c502ec709c60d1c8d1f4348233d819f60680034c8361c19f40d7b06cfc2f9a17a21a391a3e8690467b033ec0d00069906c3833e81af60d9f02930182885f28c1e43371b4b031323139438ca1c8616917632177833ac0a4d09c60ac81612175e0ceb0305014983d2a8d874362a363919ec0cfb0340019e81a5e0d3603443d2ca161a18381d760ef603d003ebc0fc807f803ff03c590fe08ceb059387a5583e40d8746c72f0e819ec0680214e90ad90d1c0688060385d8c08cc88ba029321aca14f90a8c2ec642a6049b2119920e208ba04a33084c20de2be728a10e7a854f41fd60f9040251cee8e7a436a036b81c540e5783d70afa471521c590da80dae073b840260eec875d19fe9f142189068648ed233d80d78af9e1a3ec29821850ceb0f4aa361d19ec067a43af120d57cf428d189d057415fd11da0233224d920e208ba210987c882185085a849e598a0cf48cfa467fa33d819f6068006c381b381afc1f2217562f1d832722dbc0b70075a077703ce80fc007f907fb03f790f128b27052b02e790e4cc2201c9f0400611f10900844208ce423330930117c08bb210987c8884ba861c175621779437406c5440da33ec1a6c5d3a08008626578e81b1510368cfb020e13f686ffa1c010da80dab039301bb80e78fc960c4c8c4e461b9f4386cd2366d0d9c8cf6033e033ec0d2c0699034c033e81af61f2283a10686604c4032a118a6d2d1b3486ce46cfa33d819f606800343033e80d2008ce61128466a0190233908ccc22b0f910f5e9ece435ed1afc8cfb03400347c19fe0400449b2114408a0873a8438119a0da80dae06d38f0ea101424d920e208ba210987c883f1014504837894690e309468200224d91af68d7e467d81a001a3e0cff04a3241bc40dc233908cc8451022821d286ef0393c784e2e9a0e2cf01e1c9e05d242e302e39eb342c9c780041dd60f9036b80e2d07ae0c9c8cef033b0cba85d32433c587c1b5928348dae06ef039e879f643820a54f4c208028ba7457fa2bf9158e05641e7a85e983472998519ec949278748b27036b236b81bbc0e4f073d0fc9087042cac7a84ea7e818904fa149c060976773bac0803092a4d6804949ea31140a0e504ea9dac10730274c14a47c3d07102754223e06241001119cba581e96210700ba826ea080084944495221681076206e0800899f026809dcd0a1306e62e683c7a0a4c929e0800867a035e419983572357d0d608cf6067d833f80d7806c506cb8177925d0189a39ac40260d2806a951f70401446da236908c404320256212c849745ad46e34193914bc0a5f0ab10400449b2241c96b4177915b4206e0858206e8316976343472347d19ec0cfb03570361c1af6cfea19d63f707ec9413308cd040060b99059919ec069906c38189924e4061c02ef235e91afc867c034001a6019fe21e202bd215e515ac081b4272020f8274505c443c505a669148c2a5e5d0cf7467fa19f00d000d6a06bf41648200215e95e1e15e60d6806bc208b85de9fb80fd8c7aea177a74c6ed220800893647ff8102408140816022481128112c08970226012880e8a074903a803a980eb20eb6475d03afc100c0406049f01426090c22bc08d888c702c0812b116f6058642c2230bc5674e98dd9ecf3f209ac1a190d108cf6034001af01b340d8e5d5b305c586bc1298343234390d109de9467b033ec0d0006bc06af836397a95048c5e02062642bca1b150bf25f465ec40bef2e85406b421b1031c099c411842d5033ac0a4c3cbd60b90ceb822b061c02b50b1ba08822ab82012b68211c8c1059b4110398821084410747303f874c63af80ead0eaa4293103fa07cc3a69820205de606306bc84e3030e845ba189a142c21df474d3032c7a5ce602174ec0e7448f821fc20788dae038b0395c0b60305c5991a17d8819605e9474bb035114de2be00e9d40c41d1d0a4702aa0154881be305c42d81032074742e9d0bec40c80747211041d54903c46d701c581cae05e96069016c177bd032c1d2e875645d3a2b1c185e294e7e5f0a6b1de0a1859236414a074f41752061c33d81b0e41b674c6ea3a119404ce205e216a819d6052618183008a03d0da0881400c4e46c3a1b110d8a8cf6033e033ec0d680d9a069f034181b2c40a110ef902592012a391074d21498187c1281204122c6d15d6192a135e279e19ce0a960da5b02591b34a1df467b01a7827a433d81b346d2e19d60c4e436221b150cf80cfb0360034181b2c408145239020908820e8e429501d39601284d90319015d85ef501f8221501f408848a4b02d811f5822081d5979f43a3a18560e9750ef81d59165408af046da37191b9486d4036c039dc0e5010090ba00ba6829340668615826bd2f9c36b80dacf7de19d63f9607552133827b64057602f216a9fe34fe40189c86c5467d834d81b2c28fc09d540162024901350d328d36467b033ec0d7806c5175705de8274ac1710bf005fa4c5b05aa1fe6a185080528aa70804a39dd1cf6bfcc036a01b601d3486fe06fd8f5a93dd009da035e23a5d19ec09ef434c826ac27541a191a1c8688467b033ec0d0006bc069b036390e6c4f6c802c401242a9100641d2ec020467b01a6600dc1af01b34401b469b233ed757c13a91356fcc27fe604ea426b283690efa28581d349ee87ad5075643272ffb01d2e86161ff9813a509d484d603a72ffe91b0e8cf606cd0a568194e8e9a43340ff301d3c8cba42a0014e47ab0980a0c4cbda409e6017791af4867c034c04e4834ca34d919ec0cfb035e01b147b48177a115e3fd31fd42444d13560b7b027522e990d328e4e439421ca519ec0dab036c01b680d780dfe06e50387c7ad404f94236215610a043a6a0802853a053b043e5225e0dae7f593ec2189d0401473d28e451b5c04460443938f8200af5e81d2ebf90062721b1519f621df069b0133827b604ea44d5813640e9c87564537822bc506c3fa84804a39dd1cf486d406d7037180dac046c446da217ddcac444d16f60ba64393239390e508729436a036ac0db006da06fb837f81b940e1f04f7211b1681015627ed0bd7a074bafdc10b543f8c42f6013a90d32aeb31a6d0c4e4362a33ec43be0d360267013a90eac84d90595022bc0e9c8a6f1fb98fdc920128e77473d21b501b5c05b106e301b581d1cbdf711b7052a7e9d11b205af8e8e9fb58313927a886c542f713f785eb817b0264415ea7de40e975fad216a860b8bf6045f7817e0892418995e0206c542bca33ec17ec46e27e1c3f4d430e018991b0e86c5467b033ec0d680d360274a2fd858dc16c4747417790d788d7a46bda1af919ec067c067d833f80d2c069906a501ab81b0e0d6a06bb81b380d4804ea46272189943be09ab04dd21850099c3f231f8f215480eac8b2a0457813e90dfc8dfe436a036ac1bb60e77072702e9979f6174a1ffe0cd7058b0171516ac15e654508660032f0fc6508f0ce8e1d1c87564595022bc23648b1a429d015a475f08eaf53a9bdf7855582abc20128e7a46d701b587d840c4e43132fbf860b885b105ad03a391d5ebdf7722105f8061b82fb809d28699469ba33d819fc0d9a06cb8329d0cbc323e0c4409db1f5b8fb250aa20aae0677040250e788e7b46d581b600e000e6606fd813b07daa8d874362a33d819f606bc069b017797ad404e942fb03a6909c2687e189c86265ed201858186c13cc02ef23a690d788a07467b01384b9f4fa797d840c4e43132f6900c2c0cd745e30d874362a33d819f606b4035e034d80bbc84e945fb017e058dc16a87d568d874362a33d819f606bc069b0357c0bbc84e945fb05798627218997b48061609e6017790d788d7a467b019f00d320698027204e99f430fa650ea00eba075fbe819f2a8f6ec7d243dd20627218990c2cfa3e189e07da07ff3e6e9f302f7397b488a5703a883ca81f360fae03ecbe2b83ac81dd80fa807fa1ee93e7c849b2f9b909440ebe1f3c031390c4cbda4030b2f0586c3a1b1519ec0cfb035a01af01a6c05de4274a17e1eae43ffc7caa3dbb1f3483fe9f32cf9950ec00f4707e73e2b9ee9031390c4c86161f2f03ffc1f54f95a7cb487517cad06d4038d05859f2b8f8ad1e54f95a1f363da45e0b04014237011c811cc08e7076d83bec7ba40c4e43132f6900c2c13cc02ef21da10d788d7b467b033ec0d3206a9068f81b3809d284ea4653a138409ac04f1076ba19b00ed48a4f02a001539147c8986092b8383d1d8c86d40375049882670f6ec7ba6862903290f76c09d284ea44d701fc916543e1e5eec0f9782002f790189c84f11efb0206d0cf48cf7467d233d80cf80cfb068b01aa40d5c068a068f81b387bfc05795f0101e3124e40569106301fd94ea63df779f52deb5067a2cec51e4121a7bf80b5f0f1936ff53a98f7dc24e420c679f52506080304004200a213809c4042e106303e5d7bbc8cf60357015e516be36ff43c629d4c122c082e4222aeda82002361d19ec067a035901ad1ecfc1ac80d6805807aff0d37467f0365dc474293c0a5007c143c6213588e2cf7411b0ebd8923a70626430e010010bbc86bc46bd235ed1afc8cf6033e033ec0d00069906b50359819fe04e9427521600135c3d7f10370400449b212840ef8080e1ed5a1af11af49ee8067b019f00d320d87034c013a57b4813920bbcbda446c3a33d80d6406b402c038ac8627218990c2c05f8061b9d6f840da215c085c61ae0bbcbd890627218990c2c093642ef230dc0bf004e9434ca34d919ec0cfb06cd01aa8194e852c052d054e82002361d0d8a8cf6067d819e81a6c04e942752271cf584100110ae042e16350d360ba711f18615826bc8a4431390c4c8c2b21350400435e235f919ec0680034c81ab819fe04e942bcac42d016c42680bbc862644e33b3c9ea304ac849b21af11af68cf6067d81aa41a3e125729710b2b0fb90400449b222580898163a7aa605584327229dc12d65c320c9c8e1a470fa1b500db40e770394832e90b7c2e9a1afc9f214340033fc91cc934832742dec115c231974752e882f370dde0380812b1150c08c70a0b391020130e0603830286c28c419391bb686f0436a01b681cde073e1d2c864c9909849a84df91638830a4f194ad410016168a1d7117404e482002134009a297ee2798053e75070c66191f175d487022e380b7c12b20a123d1703b12f42061468a4e09d8bc169e7ca40251cee8e7a439f21b501b5c06da037501bc0647c3b5a13bc13fa0ec4bd075e82a2a69e21c12490a98249e1a2c868c468d233d819f60cfe035e01b140d60cfea149cf3c677ec193a74c6ebe260d0052679dd04ac4487082e82b9082e83b12a31d09b2a1ca27622f0e27a90b8f09593c4102670f2a919d63cce421b0f35d79c085911991a929c193c04e95177a1bb83b92f0e92834a75302e083ba918ee3c78482a05a082ef21af119ec0d57035b01ae40d923cae42c8b05c9e6581dc90b22c18215d43cb542fb0f1e119ec06a006b78366877a00eea53a9818701dcebc2e79772ef7575a91cd9e442f1ed43bc8a161e3f042e8767c17790d788cf606ab81ad80d7206c907ff8192918be0ac6269d07625e218f290124e8d16547811d3821b07c200ee4bc5f53a98f1b90bec28f015f2ac1880a943c78467b01a801b3406d11e4421c591b5c0e4f0870240d50ba48b7610ef2170434108c3b25db061c1e3da8779142c0ecf44e30140178fc332342c4b3d7864f0185845de1892206a8dae072bbc53834b01a640d92064a4324a31980bf40bee13b9aef3c4dd417790d788d7b467b033ec0d2c06c903670192918cc0c5f0832aa794779e09ba51d70eea5deba1af11af68cf6067d81b240d9c064a4324a317c18ec419608028ba742f4a3b9d158e0afa42b8820b9274488ab05bd846dc46dc15c00ae205e94565082e854d8f0f0da5c17a8784a0eea42670f0e5e0cc366926feaf96783010060bdc056005ed01dc91dcebc2e1e02a10d809d48d374675a222871521c590da80dae06ed8393c21c085d245bd96c19e0a0f0650bdc0bda027521a651a6e8cf6067f036681b2e1b4b0c950ceb782d04440447082e83188ef60325410d8099c3bf1435e235ed19ec0cfb035b01b240d9c1b4b0ba7a2f683254395c0e72edc6174e8abf111383b9d0bd2864e43952395d0da80dae0393037781cf410e042e922dec16f410fa095909af06158bde876b233ac77d2a1de450b030ac1d9ea2f628230ba7481aa36b80dac0dd7038b0395c0bd2bbdb03b927c210a50179b573d323e9113a2afc76b691be2e9f05de4675831dc76b686c9467b035bd844c31dd844c355c0d6c06b906c3818910c2ca356776c8a9b02628261c77760ed677853b6915fd0e9e7781061609e90f861dde87c85dc2410e410f642ba194c075c03bc85d513ad8495e1dac07ca771710ae4535015390a7c0ca750b7a185813ee1892110eee560800867a06978366810369b4b0477824a951788d1743462346940f6067c067d833f81adc0d860362834dc09d288ef77290446105d0400420105d38107c09ae0272217e00c48af70185d3b7407c303a7840603b7f44833b848a289f5c849b233ac4aba3b5b4ab18946824a234591a368cf60340036680d98ed7209b004d9040da271c2ef410e410f60e9e76d10ba75db48c31919368afe457fa180417d417a63fa22e9e0800881b433d233e919fe8cf6067d81a000d9206ce06bf03e18369606494325231dcbc6c10010872087b1037040046bf280c10d000439043da0c7849b23e7c0ee40eaa128d0b5702d80788859599749d470ecf50b203a9d2281093646c3a1b1119ec067c034701a48c25c33add93c46e4362c10010ab40ab607cd03f181f6e8aee5780a1ab91abe86b0467b033ec19fc0d9a03628365d24ec19a8653c34ac1aaca3ee75583b235d7c07f2820c881b820021498762e899f02680134409a40748079383cf80bb238804a7905097621064a4324aafb10c600c762795061c275b04005d670ebcc738e3afa42ad02ad81f8c0fb743ef22bb945ec06ae43582313919ec0cfe06cd0365c0c948649432f253d9d7c3328984db09c8595045015db4979b48dbb1139d74845014ea60dae06eb812690932b0ea573c0ddb82f505e9820021005759a86d40375012690932847402440122809588dde46d701b58105c88fb1d69a15680ab80fb747bba2d799adceb4516bcd73e622c0f7a47ebba3d9c3f3aca86ed837a8757e12b267f21140576d25e6d1b5c0474036b0375c665aa36349a7b2948200a2e9d09100b8e024caca150dd486d40713038e81c7c0e6b0597016990c023aae44330ae78261242c1d3241001126c881702060237808e204a103bc81df00ee48b5e029301425829c2cac6190979b576d236b80dac0dd711b1ab9d41b8ca23c22870eea5cda8c26c324c12690932ba7a61110b2b08a0236b80dac06e906eb81c480e280716024d2ea0024cc1899278ccf5e16ae8bda60c63a7a0200a2e9d105c8434737b0401420701090444e0afa42ba21220122c30ea53bc220386330f7b8200215680ab807de47bba319816aecd6a1f4c8ceb05abb32d9873864e82a0864484a38256819d6e94a0800a9ce10f10177909d284ea44e3a9c386350cba9b6dac2d143ae09c70275213642ef419397398853204b3014e00a740a77025a012690dd48dd7436a036b81cee06e40727832e90cd03a1e5d1e22cad971cbad59e9c3ffc1fbe859411b70400449b242e021840c3e04a32189914f6046106c3a1b1919ec0cfe035001ad01b340d5602802329d0a9c8630025c0323d163c85fa02cf010b856fc3ffc741ca46a07fb83fe81d6c0eef079d83ea80fc207ac47bf23f590a10343c05af39fe87ff8e7e41fee0ffa075b03bbc1e760faa03f081fd10f588f7e47eb2142068780b5605250bf610ba83027430b33239971a1640738e05090200224d973d839de42048102809440ebe18100eaa82002156817760f9a07e303f2c0fbc8fb747a7a3ddd45b62e8b452501859734ccfe4165439d703cc8e7605f861fa20ef2e74e177407ae43e0a2929726c1001126c88de023881da51494c14e5d342e9e6daeb83b1cd88e6cd738839c505af07e985ad22209cdb0cba40ab0b9b7024d212c87370e6d215fc8afa42f88acf833e01b01797c2c9c8d94cc31164ee6d216ae3baa16ae1fba1ffe0b570fe90fff1bf50e44072d2848a1cc38156114f439a61ccb0e609c1e4e66d08f8049a46eb236ac0de4398103272e5f96e1606701975064e5c2e0e375197485be71e7047c024d21ba91bae86d406d70369c0dc00ddb03720e4751ffe383c47ff8c3b11bbc1c3970b48dae023e0375c24d4e171c85c2cad212c329d279897da72e68a871c2e211f0093486ea46eba1b501b5c06e00372391d832723ffc1974b8dd423e012691bac8dab03790dc2dc1e41939093286ea46eb2375d0da80dab06d70369c1b760e17071d038f80e480e6b037901cd01cfe070e07278156114f4391f5986216407294394b065d2e3750b7ce5027098193a0c9c86390338032e9197605be02e821704168e393f423e1d428200a20b971f0387e1c338e1fc724e88fa1c97831bc199e861402848cc99189caa2a1b0f0ba745df019110a8039284507830f999342d787b342e9d096cb92045df019111476046810d738fe174f0fff1c8e383c822a36b19c8c01939709805c963f9064e47ff819c01974b90b423e0dce4682812da1ceeb0c3436a012280dd412660802b8fa024ca1ba90da80da7071d038f80e48082e42b881724165c169a0bd28c8603010d2842a2c3ffc122c1f260b7c38f3024ca37595542e3c20802848a05a536498200a2e9d0dd48dd643762cc310da80dab036c02c9c1b4e07110717020b90ae2388c02f4a2b3c17f415fa0802864e5c54812650dd48dd646eba1b501b560dae06d3837dc1bfe0702070b81cc81cee0705073f81b90105c8cba47ff8e2a87078840142df0e2fc7000886608d5040145d3a18880964045602760e00115cc08660435017a50c40050402a2ac619143486360667a17d051b418700ad416320ae2e0020802864e47ff81228122c082e58618369d0dac8cba436a036b8197606ea03930399c1cfc049a423a023e812ce07c942e8243810b8205900595b8878314018a4647c2e9d240e057e42f802f7d51ace19c70fc387f1c4122d787dbce2000a12e1f616bc3cbe16bc3f6a16bc3e7e70d00c6f151aa1850189c8d874362233d80cf8386146a58e1a52374052605af03de90f52863104db82998513c2d783f4417a9c3342d787ebce18519ec0d87031321871782c1af01b3405de4653a30dd9ebc19390ce0e15e08028e1a4821070e83272e12c093286ea46eba1b501b5c0e3a071f01c380ab0867263f904014245020b91b4e8daa436a036ac1b8c06ea070d01b8409348558425902a1db58c2d787eb41005174e864e47ff8dc801d6c0eef079d81f840a12374b1bb68df856fd438111c0c219500c7c0c9a4326217c00bd2b27805fd815610ce4381e041721229833c36a91b5e8dab036c038fc0e3c7412174eb6e15bf7032690c9885f01c0505e98200a39bd1cec86d4036d0369c1bb440fa174e8fff1b252326918d40bfb07bf2e0010da806ea6ff3040146d3838e81c7c082e4597012285a7c100509348499423a012c80914082e46d3a1b501c3434f30ab10ba7463f8d1d06f7817a60e548e57472d21b501b5c06da0375037780db2c41e08028fff03fa2de846dc2b7ca5be8a39bd0e728e76436a036b80db40da7037203769bdf43ffc16ac0fd6460b832690c801f261ffec3b208028ba75bdd0def00bd2872a472d21b500db40dc6037501b640934b51c093306341abe864c8200a2e9d1ffe0e6f439c21ce968e806d406d581b6061fc30f70395039fc1c5c04994417217a5240e0434031a0333d16ac0bdf02bf0fd68327219506f328e76436d03768093484b269ff37720200a2e9d0c9c8fff1bbb81269093288fa05ab03f596f02860c064d2326d0ce00c7e05f5015616b9c870e421a036b80e2c15fa174e864e42f4a1ca90da80e1a0733815610c7006700c99064e46ebac3f91b5c067022650fff063d83269182e0b561fad040147ff8259c093486ea46eba37690da80dae036d0369c1c7c072a0735839dc0e1c0e760417215616eae07f45a083737832723ffc091437521a0a0cba85d3a19390ce00672187f2326917f616a208f8049a4375237591bae8dda436a036ac1b5c06da0395039dc1b6e06f2073f81c381cec372e0ab10fff022c8fdf832723ffc1974866403262d92816ac06455a1d8fd685d3a193968200cba5b91817a50c6836ac464da25a80be46f260c9cb64a43321d428200a19396da8b70a4207011f0093486ea46eb2375d0da80dab06d701b801cee06f2037201c380ab0b6b6065d216f8ea1419396b0a36a51b70a16f86b30864e5ae02cb0c6c948cc76dfd0b560fed0b2a1b71010056dc8082e5b67a12c808ac049a4375237591bae86d406d5836b81bee07020392039dc1bde0705039a01c381c9e04ec02e5332186d3ac9f06d5424587c7419391974b467473d2d7a11b5c40ea0800a1d7040da13602754d0d96a6285096d9132e91ab02156108f8330c09350401424481228086435e81aeb216f9a33c10056d54840e023e012690dd48dd646eba1b501b560dae0370039dc0de406e40387015616d60864e432a02a1c6222896a0232046a8327232e90b7c1799096d0634085e8ccf83272d5810b2035851b44a19506adc8c7b193c0cb810ab088fa02a102a1c093486ea46eb2375d0da80dab06d7037dc0e040def06ff01c140e62311144ed0286c12d40b7b1a0721159acc217d86b8084811b41a1e89ad5cda0516541d5a6cb285dc0314818a80ef8367a05958fda8200a193915d4366103fb212286186082e465d2369d0dac85be036a036b80dd40710038d039bc0e30049a45670d92909640cc70ef187f282b4816851ade86b8467b019f00d5c0cf75e3d064e5b28a40e9122c0dae07258393c1cf477726bd03467465d81f281dac0f8603e23646886c8ba7841721741218c369e6bd2040143272d891109c082e5ae72369d0dac8c7f036a036b868ceb0d00375037b80dfc0710038d039bc0e3005be024d21380159c064c42590331c09f41de303f423ded6c1284d60f55040143272d81118fe048a1970220b90b7c0da7436b2c3400da80dae037501c400e340e6f038c01269159c064c42590331c3bc6360147bdad70c691421e217e7a13a9187675ba0802b5ce421935da8200a193918fe048a064d2193165c0882e460b81990198e0da7436b21b501b5c06ea038801c680e30049a45670160409640b0e0fd105240f73064e447d012690dd48dd6436a036ac0e040e7703828286c19748c6a0a330b270fdd35cb024d2259c0964046a46e3237290da806d8039201ca0e9942ca83f441005105c9395123d064e43752375d0da80dae0392039dc1c9e7772080084d9026c10478200a1939093286ea46eba1b501b5c0da7071d038f80e480e770727820b9197485be02e821729165c0c7f05730b4f82002134009a20f27079f01e490c9c903a46d701c381cf40558465d2150019760f1e52fda33d8165697f2174e85e95a2a21ca91cac8e57472d216f80da80dab06d701b680dd407260725037780db2049a595a849985d3a2ef86adc3454431a016f86afa32c30c993474085e8333d3a200e7e473fa1d010da80dab06d70376c1cd60dd6191f0d1d824d419390ca832c943380337c0ab0870e470fa36b80db40dd703948126912ce174208028ba743272ba5865d2221002ac220b96618049a424ca23e812ce043202448122821c08ba646d701c991c9c86f8072b839a81cdc06d406d5837dc1bfe0e1706ff0d4f5177c30824338064585d3a19390bd290dd4270088f5198e04fa032a013b0662c8bfe6609040147ff83ad81dde0f3b03f0814246a360558470d21c391c3c86d406d701b601b4e0dd706e5012690932847c0259350a8200a3ffc68868474023e023e812ce04b207bf2d4250e548e5a436a01b681b8c06ea036cb4f59a50082e85d3a193968d086541a4422ef8697434ff064d22feda79c10051cde8739473b21b501b5c06da06d381b901bb4082e48cf846a85d3a19391ffe0c1702ff017f01fac85241a6b21b501bdc06fe0737813800c98862e0663813e80f588a66026b0289d1a948d4b467b019f00cf4069a10f104ea8200a19391b4e0dbb06fb837fc0e040e17041722868697c086b42352cc591b8e86e44276236ac1b5c0def06ff0437509c00cc709f504014463010c8630c151608028ba74320031fc0c02060205ff0d2ac105c8da746d521b501b5606ea037433229a4fa36b80dc8070c02a2ad280093286ea436a036ec118c21ae68aa10060802864e46eb81be021ba84994663810c809c0046a46e32371d0da80dab06ed837dc1bfe0e1706ff0cc4909f413b219f4af035e3b0ba742f4a18d068bab474085e8333d3a200e7e473fa1d010da80dab06d70376c1cd60dd6081d0126561d4191608028e6f473b21b500db40da7073583768105c8499424501224322cd040174e864e465d2d1511cee8e7a45df01b501b5c0e67447b040158412c3f861ee0dae024ca20b90dc8043208d504014327232e91cee873c473d21b501b560dae037501cd80dac103a1a22b08282c88fd6824cac220322c12690dd48dd6436a036ac1cee06f26833059067a10ba75872a7d7d0c68060c193733ce024d21ba91bac8dd7436a036ac1b5c0e770379039fc0e1c05584293010011ffe341a44cf8134009a204d203a403b1c1e4e0f3b479f01e880bb294f2680e064e47ff8d0401974b41345bf0fdf87ff812d9115c3f7e1ffe05420f930ba743272188809f289ee4665a207828109da9986216400a12040059fea1568156c0f9a07e303f2d9f1ccfed16541fca67f2cfe25ea4313a16541f4667e68779188b03f5d164e1fc20c9cb3ec42df032e90cd02fd842ea333b825b2c44567cc85820667a18b980543b9c622c30c80fd10fba459382dec1f6e84b65888a2bb90b040cbb151aabc050c5cbb2a0d780d9a036884bb82ef419290c92863265230fff14f70fdf87ff811d008f808fa04b3812c866c80ff707fd03ad81dde0f3b07d501f841efc8a4a0633019290d9286ca46cb233d80cf80cfb033d035180d780d9a06a581ab01adc06ba06c301b1466f4859019d1017790a1233a3429a02998185c4b9e0a18144a0bd40ba7432723ffc0b220fd659c2214d014cc0ca743d6219a011b68dc646e3a1b910da80dab06d701ca81cee0711039a039fc0e2c05e9465d231bc444e91ba159f04004200a3ffc144e84dc04db8206d0f58884e10fb882e87ff8cdd50a1213b108319e0187ff8177966da0fd64284831390c4caf8d5ec5040045750142466468c4e531a0a3cd5ee0883e158d040059a18cd191494334e19ac0cd010ab4055c063301929237c16721ffe062803150327c0c9486ca433e035b80d7405bc166f0c1e060f831980c948d96467d81b14664e311e0f820f7f07bbb34082002267c09a49196664e333819968cce40a1230a31948b09c8284b04f854b829280f74076903dcac45820748f7a46d704381164e3dee126c852c052d81ee918cca4a660881fa20b20ba220c4cb2a20a000d87977bb05c848f049983272174112d6096702df0156165580638465d226fc0a84874e080284890433814102a2c10051b4e0dcf041721224656615160c9c86ea46eba41b10da80dae0339039dd268c1005174e864e424d2126508f808fa04b3820b9174c90e0424481c991b5c06d40374839a80e72308246ed837fc1c2e0c9a5966a17f0656606540a8b070e470fa36b80db40dd70394ae9784b3025ad102c2b3c57d4cb551b5c311144b3812691bac8dda46d581b680e680e76589f0e6a039cac4f838701d000ab08ccf42a082de87c742e9d6592864c45df063898412c3f81b5c049a44b3b111853f32b48737a1ce51cec86d406d701b681b4e0ddb03920393c1bb4049a424ca259c61d474ca0b88336e0802849a424cac3a86208b2a40219050486eb2375d1b560dae06ff0393c09f2896a0ba104014433891e83132336d362c361e126c861606272361d0d888cf6033e01a380da0094645bb866286d38376c460812b2174e864e47ff818e4616430d71920a1848184e0cb603fe2c9907cb412650dd486d406ed838e81c7c04ac459702e385a741b501b56072607251d328200a38691c36870e436a036ac1b5c0da706ed81cd01bae0739024d212650c98b105041722438095888fa0c713243192d0c4580fd8afe1463b83fad122c049958460dd785538bf8517dc05fa063b818e80c4c8feb4653a1b15122c0cfb024ca34d81bac8dab06ff0c9141eb6861602932e4584f7a26ad18bc2d9c630e3fae63be855118f7323c824d2c7ec24cc193961e0322f42dc016e4634c07c857f0a31dc1fce8916024cac1945a741005174e8fff1911a269c1354079e4804a1cf11b560f2643840a3f98fd0c83d20128e77473d21cf90da80dae036d01ba80dac06f0024d2126561d431fb64232304047d04ac97f0a31dc7c7c3ffc0f92afe1432723ffc18ee063a03fa2329d122c0cbb024ca1ba90da80e3a071f039dc1974866e05970b4e9875903a97f0a2fb80bf20c7717808c7c116d60b6703f4a3abd78f43ffc1d6cc6ba174e864e47ff8316c1ff687cc58f2a2d9c630e3fba5fc28c7707f722458093297600a410ba7432723ffc63728c5b032c83afc1ff6b1bb17f0a24d917dc05fa03132361d19ec068e0350031dc0f988fee448b012650dd486d406ed8383c0a408a7a02a081500095887b844ad0140108c2251a16d631161fb731a258d303ffc63540eb607ff8bf8517dc05f9063b8bc040fe885b407eb2be1c2bcc2dac16ce311618c387e987ff83fbd16ce31871fcf064e47ff8c64116de05b8079d03fbd0ba08e4f46d70375c093287c8448b040a01fce87be4525309b8200a2e9d630889a704d503c99630c8916079ba149984dc12652ec014860c9c8fff03110c5100f92b160024ca1ba91bae86d406d70376c1bd40702070781cc81cee070e17f0a17d818ee063a03fa2329d19760cba42a1014810ab08a1a429c012b10b9010b04bb7818853acc3ffc121e091603fa231dc61368a4a07bf240a11b5c0dde0387039e80958864e47ff8177960b886bc4525033d81efc8d87029c018990ab0866902a130e698a0afe1848781225874417d8622cc4d60800b0b450eb81490119c84e842332107043a4845113750c77031d0329d197631285895ac4b161908b2b622b312a0933049a46eba36b9864410050c9c87c643f4a2458093286ea436a0383c1c4c0e3e073b832e90b8c054202d42148910d42b9e15d4c1125d10112f06d701b591b1c19390e1c0e4f073d01561220a17420800887e02bd220f82754126961d4126611f618e2080284ac448f211f00dd0ad70105d0ba74375237690da806da0395039d983fc2e9d1b4e86d9436a01b681cde0e5a60ff0cff578ea1a0017dc7c460b283f7e121ec2d60802848a616f30b5105d06720b9510c5194f0dda587021b68182e0e7619350ba74375237690da806da0395039d80bd2860c19350d9a4367233d819f60d8706bd88bc831342e9d1b4e86d9436a01b681cde0e5a0fe88c9a8595903c82ca231b839c8c209182e326a08028e77473d21cf90da80dae036d01ba80dac06f0024d21265105c8488023e04ac90eb84e9856b05798523814a00a54305c45f7018991b0e86c5467b033ec1b340d96031d0192926a01ee608008936446f011c40940049e613305281dad2eb50c930c77063b2fd8983e018991b0e86c5467b033ec0d6406b406bb01af01b2c05de5843b08a8595836b881ac1498324c2b6c2d0c1228417417e40c740c7707ff81714c6d42e9d1cae073902f4a32690be0193260ee0c4e46c3a33d80d7885aa187630724367233ec1af685aa194eb06a435b235b919ec067c035e01b11756432fc0cbc2cde16543b9e0b508499471f21b50375446dd1b1c2a38151eaf9660b4afe142930c12977bcbf61193cbbca189c8d87467b01af00bbc8526609d0668194f304e17ec232785de4aeb523eb05d4177ba32785c8a865e065f819290d94867c06b70b3783272c08114bc0a5f029881d401f5e055846758386d1b560dfe02930c0d50ba8c0be5fb08c9e17792c0c05df4bc6a17acc02a0a4c2ef75813a18500c2c07d247a7222bc27cc31390d8a8cfb06cb019250bf22efa2e850400449b2bf6d112c044c075301d701d740ebf06758c0250ba8300d062721b1519f60d9602930473577bc14985dee865e175a864a97fe031391b0e86c5467b033ec0d680d9602930bf610c9286690335058e830a0bf8517ae0c2a05eb030ac0eac8e974595022bc11b68dc646e3a1b501b560e2f071b0bad447380581032523abd0b0c8a4e05bd83a3916ce46de0bbc86bc467b0361c0c4c85265fb32fc343f22f95929229e597712eea97e7a30ec5fa2174242bcabc3976c415a45dacbc6a0800af01178e818990af4857946c3a2b5819ec081b435e015882ef4be550c1c0c1e060f818400c2207a003ff0312919d60d87436221b1519ec067c067d819e81a7c0d5f148683dfd5f52057a42bca100115ac4e8e08009239078b2be6108540569040da3fa90830041a05b38279c1eb487f04537822bc165446ca08008aee441b2ec186758bcd55ec8af8e4367233ec19f4878a5f18bdf21494bbea5ef68bee061b8329d0cbcbdd60800856a030e0bc040c4c8aee46c3a20d819ec2ec14359058097bd0bc750f14bdd118540bd60653a19a45dd8323a0bbc8d7e4340033fd0f141978197e2cea14deb8fa0802a759467321b501d0e8dc606d58236d1b545cd65e1c2f595ea30bef05f7030dc0af28ca743582197819fc0d97191d0d9a4367233d819f606ae06c3835ec5d6e189a5e8e0579435721ac15e028cf6067f01af01b2e2f330bbd040057a022b6817de2f01178e84e8c2bd417790d788cf603570361c0d921dff03132bcd9193cbb5a0a4ca7965e5c21e25e350c3705f70329d18be323a0c622f7a0cf48cfa467b033ec1b0e21be189d06ce06bf2eac83572357d5e028cf6067d81af01b3406c55d5921e20af3067a57848cfa82b505de8200233ac189c974249ea2361d19ec067a035e015a80bbc856234570c2a05eb82f580af4aeca5e030cf6067d8361c0d9cbbee0bbc8d7b467d81b3951441ab91abe8cf6067d836680d8a1b4b0c4d0ceb177b24c210f144b7d7234bb885dd48c9e17778177953ca25f50d792eeb45eb019295bc21b2625a6878a194ea524467b01af0505805de43252473c831c36690d9c8cf6067d8361c0d920d7b09418c4e881aa45d424cc177923a41aba5d9a05de46bd235ed0cf80cfb036401b3818f4bb0a18540bd609fa8c8e835721ac119ec0cfe06cd0365c194e8669191d1249191d040043132361d19ec067a035a0206d109e2c6e170c251a12f4251a0af49df90af306c946cb233d819f606bc06cd01b15756c1870313418991876061c0653a418c2ef42e9d5d48193a1cdeaea222870c570316064c839ca39d91b5c06da0727837680ba4897e0933064c464d217c031c4410c24d412c812d4049a45d3243f46ebc19390ca805be33f70dae0e73222b0959097b095905695cf70b6603208b4f8259290f832728e44223ab8fa0c9c8dc646e521b500db00ddb073b838784d6012b25cd88e721bb68499436a037191b1c5d782e8c5e6d0932896611b1a19391b94912f436c033388d9c77805774369c1bb6407208008ceb06272361d0d8886c5467b019f019f6067a069d01af01a7c0d5f06cb0b90d0c94864945ed8b94d0ab40ab615dd05de42fc831dc2e848eea0757a1e287dd01fc80fe02e45517781858185629e50c4d0ceb11778c4e8200224d913d489e6422509d792b1815613c408e1e446301b61493c14c85c662ceb42db02d996dec14e047d08dae036b0375c1cae07390feb0b77c080288da52ff08ddd118c0ddb43772377d355a082e436a036ac0db01fbd072301c001bf604ec02e001939174c85d142d5019c4140e84e103f421ea90a1007d107738b82514963c3e5c08840044cf83cd922d23bfa08008c160787a110409d28699469b234dd0d388cf6067d833f80d00068e035e036680d540d1a03588b7ad102c075c075f03abd0b2277c6126c925704952125108ec094644830a3c90fec0fea369712fc43c5120d0bbd040145d3a19391b8c8dc7436a036ac1bb60dea06fb837fc1c5e0e360723812b109d80581046382e3c0a0a8a064bf7217450c000cde0433817010bd2882e445582b2c18d6058545ef8c978200a2e9d0c9cad9544a3825ac0968096602e8a236d19be067106e32371d0dc886d406d5836b81b4e06f906fb837fc0e040db7039a01ce409d80505450d0281d118c082e4e368b65c192e863845f502fac21342e9d0bfc139a47d0853c46d701c291c2c86d6036a036ac1bb60dc746ef0ba74327218880ca82d6816bba2a78199c05d142e52231c343088da46d5837190df806d40276037fc0e64982a4ac605ca16b785d18393240b1550439295adc8dab1b550b7a0fd10724472521b501b560dc603772377853b0958c43ee2aa012b3a37190da80ddb03920a8e4cfdc1005174e864e481e265d057fa0dae036b038180e0c0712038a01c581cae0e5e0735039b80e722cfb569c2276c5a7a8654161ca29d8103e05e205e501e610ab0854016332b48563dc193919748a8702ac229bd62ec1005174e864e568e2b4c019748a871672055885d3a19390ca8053906350156119368540169082e990b7c2d17086ea286c0be414620e50aaa0436c0b45d1b94863259feaca203cd0aa803fac1fa208028ba744d381350103e05e205e501e615a10256302ac212b10a800ddb48632c66832721888153c0cce05d321c990da80dff03991a1f8327232e9150e2cf40ab1064e564b8b34819748a8702ac2b39c59d68e4e4394236ac0db00e1606e5014f10968236e174c85d244b582e3d61fc1005174e864e4cb5814e00958912f06eda1bb90da80dab072301c980e000ba642e9219c40b80a5fe44d381350503c10050c9c8cbb165101e6855400ba646670a8e50cc805be02ac2376d0a8006d4050d836f81b8c08db444f022d908420422028d05e6c0c142c4b428403ded14cc0ceb1657a31580f1884d64abf0ceb07dd031980c9486ca46cb219f019f60d3e036285d50565c84d62ed70b7a05d321c990e5086d4036c0376c1b9408da446da231c93e41005174e864e56132b0e514ec09a6026a026a8587a8518466381990226827be08028ba743110154419dc1009439e28e451b5609a7026a02f280e000e66343f040145d3a193932e82bfd1625ab13958ba8654161ca29d8134c04d4040f817881794079852b1815610a802c11032722e990ba48b7a033202b3c0c9899f945a386458200a2e9d0c9c8cba4543815610a74112f046da959d13d609a702f10afd80c7019320f1c07a955501fd683272b0f40f1c2aa005d321749587c0cba454382e3c0ab0896b15f784ac85bd07aa9613229d85872ac340f312aa012b3a2e991b8c90485473040145d3a1888103e05e205e5031bc18340aff4567a2de823748ba648520e7f85d3a19390c440cba560482a1c0ab0853a08978236911b6a567510302318115e05e205e501e61159e0c1a02ba0afb8393239390da80dab06ed837f80958845613dd064e465d22a1c0b8c055842e9214e80e4c912f036a023691bb68f9a1cee873e436a01b681b8c072603781032832722a1c19bc0cdf0503a1749218c37fe1bb6853c436a070a95f3819290c928632239d271d4607018102ef4a2143b141001126c8896044b89ff94e60acb9193c0cbb029a018c00c9486c94365236590d988cf6033e033ec0d00067a0347034e81a9e06bc0342834f81a9606ac06b701b400d5406c5068d8a4b4574a0781474d03d9d13ae125702a7229e857540f4a44578236d1b8c8dca436a01b601bb60e77070f040240ab0853a0256225b853fc185809e889e644db0435022941005174eab5b430e017790bd40c2a0ac222dd856faab92455d015781d4c0fbb44eb86851113c04f42285093655c501d5824ae0b77023c0251951e4249a53e08dae036b0adfc11b6a5fe444f022bc0e92078e44eb84f48327218895ba419390c440786077f83c3d53e08dae036b097f91b8c8dc746e521b501b5606d806ed838bc1cee0e16071b01cc41c3c072802c084024197485d1454382e3c0ab084ac55a1814e80c34161a174e86264312216440c280616065f830a80bbc85f615a08ad280f0c0eff078721e0156763c3e24ae2aa64200211e0144e8b3a420d0ac68457822b829e42e9d0e920ea6075521d591d2ea9f04457836b811b68e5706e32371d0bd286d406d582b1c1c5e0e362289064e53ce0a06c5514aa9a15170ac901974aad743341400849b2ab5d19ec067a0347034980d780d9a03688a4bd194e86ca46cb21b310cf80cfb0340035b80d740d86035501b141a360624430a0ab9055ea87490753024e81d1c875654698a7c116f40dae036b097f91b8c8dc7436a036ac1c5e0e3602c082c1d157e471e126caa34492b8ab9c185c863202f60a8f00a9c8a6704a32171019b6850c4e5b0a6602a72319951e41001126c88de046f811c00ec4a8854493a15285068a92d45ed8135861741a780d5206c206c381b240c48864a4324a18c8185c8a6615648ab1109aca07e0800893642250225c09ac13ca126caa3455560329d1b3686ce46cf2367d0cf80cfb067f01a001ad40d7b06b381a400bbc8580092b817e40a9ca5ec425e025dc58fc9c7519ac0d7b42a7233ec1a3e495e080093c5424a297c511dc6ba21b5639fe0e4c8728436a01b601bb60dca46ef0e77473d21cf90da80dae036d037180dac06f0046d2236d118e04ac445701e681f768dde0f028e9a07678aa150cf0aa1254dc0c6655050726174d064e432521b251b2c8cf6067d81a381b3406aa092b8329d0cd02a3c065d215391cee8a66036a03d9d24fc3d2a54b28728436c0372811b68c66032521b251b2c8cf6067d81a381b3406aa092b8329d5478054e453303d9d115e3d2a18cc0936432521b251b2c8cf6067d81a381b3406d1035501b1424ae0ca7461d8a8f00c4c854e42c88299c1ecc8f6744a322de80b880ba6466da16c818ec1ed2126c8546053f29518327216f8199c256309590a774d9f0786077f81e0553da0f0e5513aa7950c64064a4364a33d81b340c3b194f064e5505a33d81b34292f5504a329d1b2c8668067d81b140c488614061581e011e1e88af046da37191b8e86d406d5838bc1cee0e3602c0832e916f4161a0d920c660c950ba7432721af01b3405de4653a17d825ce8668030a03c3d53e08dae036b0395c4bfc85e946e32371d158e06d406d5838bc1cee0e36269b06e411f4222b846dca76053ca29e6467b01af00bbc92df24e30d8724e329dc0653a36690d9c8cf6067d81b241af622f20c930c37033481779520a19260c64064a4364a365919ec0cfb06cd01b14194e8c3b24e321e2026c84ea89310887c5310279c14058a06c532a29a903b129c2826c081b849b231980c9486c946cb233d819f6068e06cd01b14194e861e029f01891529a85d4026c84f602518a773423088879128c84790286231c94cb21001126c84700ae72a2150a9428345496a2f6c09ac09ce09e60a66119ec0d3a04eb25fb83610361d35c48798b9a41001126c8896044b8a56919ec06c90325218c82798131302ef24a389e541001126c8c9e029a018c00c9486c94365236591b2e8cf6033e033ec19fc068e0350035180d780d4b035501b141a0e0d3714968a5a1112c0897061f0189113fc8c2a04e305de94aa8a59543ca7df2187c06244615059940bbc89c604ff213a5139e8460026c0442835003668194e861e029f09ff849b2495c0a9c8a7b02860251911d6144a0be42bfe126c86c943652365919ec067c067d81a380d780d9a0368836180d5406c502ef2329d0c4c8624429f018e819b68c2e42c48171014cc13c944a32153913bc095b203306bc06cd27938200224d911bc04700a25064a51c2851286e508da8200231980c9486c94365233d80cf8067a069d01a801a8c0d9a06a5814300a22a35c05132151814cc0ca7447b827580c3ca41212ce231911b70a4a5207063a194f0d96467d834a80d54a3ee0e5486d41cb711bd0d79175c10370c1e060f83f5d19d60609063313258f10862485ed864a849b23ffc14b4093b049f8263d0edc24d914b614320c60289e126c896f25d90d1b493021a0017dc06cc0c9328df0324a1b251b2e8cf6067f034bc0d780d3702ef24f9809c89dce0cd228d2467b0355c0d6c06b906c38189117ac0441146982b1859b43ffc2de41af0bc6c34590d188d1b467b033ec0d0006bc036281b304ec219260800a814544ea1d481dbc0fc60204017604eb68509063328bb901604ea849b219290d9286ca467b019f00d1c0d2f069d01a801a8c0d9a06a5813910a18051151ae0151814ce0a660653a251913ac061e28e725fe46e3a46dd1b560b7b0457248c943d819290d9286ca46cb21b3119ec067c067d81a000d1c0d4606a581b141a36288c4284975494408a2140a18050914432957d41b4a0f9429c1001126c88de046f892682a50a1f9503ea1ca0a1812574288a8368200224d90a122864446f0237c08e00779143801da5149e3b5a0c60281b028821528124c8d16468da33d80d0006bc06cd01b313c9c100150bc9754541521b1508524fde08008c66141b0a0f850a69257468fa871919f60429043d9c2282002a1390852085a0f0204ea82002a11519ec06990815221ec43cc081b50de84e48200219e81a5e081b4272221ecb53ca0c8200410010bf4130804e38192510368d97443d93ee874f2293c3a741528092214420d928d97467b033f80cf40d37504306bc06cd2749820021d702ea88d874362a33d819f6067a069b0206d10f640aa08008936446f011c0288435291a968cf6033e01af01b3406ca4f270400449b2a00d0818047003bc8a0104ee4a773434ca34dd19ec0cfe035e036681b2e9e4e473e9dca0800a7f1440b01d704ee4850904e7a1a651a6e8cf6067f035180d780d9a06cb814304e3a239f194f27ed42848273d228c5d52126ca77253e6217580a1209cf434ca1a691a6c8d37467b019f019f60cfe0347035181b340d86035501b141b2e12570286019254600239f04a32329d14fc066902a72189114cc30ba4f7e925743472347d0d20a756067b033ec0d00239f0364835ec1b3e9e4e0800893653d0019290d9286ca4366233d80cf80680033d01a381a4c0d4606cd0352c1a36050c11cf81445470e8ca742a30299c11dc0946440da12080928884f02e2097a8318018c84f24850c46a32351d0d488cf6067d833f80d9206ce035f09c74653c24d94ef806494364a1b3119ec0680034701af01b3406d1068d81779194e8c3713a42151814ce0a1e066da251912ec249a4eee863a02ef29dd435e443186edc329d1b348cf6034c814244e7c9d6c0a1209cf434ca34d91a6e8cf6067d833f80d780d9a03628365c0c94864953af0329d0cd2063a09410624832f0317845e418920f888a4f1eef064e473b83a192aa4347d19f60d470a1921ef45c7141a820f092a86e52567868fa1a4119f6068006bd8367c2430177a080089364324a1b250d9486cc467b019f00d00067a034701af00d820d4b068d814450a2086320475823b80bbc8946440da30dc09040bf7421504948200224d919ac066a031d015390bbc8a67031902519470e88ee040da12080928884f12f5064a4324a18c80c74177a0800899e02680134409a40748076381e581e7c0bae02ec89b2d12b426f542848273d0d32869a469b234dd19ec067c067d833f81b340d8603628365c0f248649452781e41473e26c54653a299935cc24d90c9ca6cc02848273d0d328d36469ba33d819f60cfe0347036684d9c06aa03628365c24ae09464653a19290c928668053f019a40c5c054e4312214c80c280558470d2386d0da80dab073b839fc197485be199f23a012fd8f1e8284a6b18284a6c6870301c24143428fe1c3415624d6e9ad248f40ca7523ca33d80d1c1257135e2335845f219260a9c86aa467da5cd8334830b83124957c0f208a4f0f2526a7078f29ab945f24736197485440ab122284bf70e1a470fa1b500db40ddb039496c28200a99114bfa8436132c899f94ce885321343819250c720c7603c923cd90a8005b202ac238690da80ddb0707838981c740e3e025622cb812340b8e0291216a5086209ca15cf09364364a4f1519ec04ae034708e80128ca3d20ab10ca746cd2367d19ec0680068b01b240d200649492ba632911401a3824ae22f903252192519ac0c7602a723cd90d5494bc02d9033ec1e5e868c0495212510b324abe0d1c8690467b01a001b0e06c906cf84b2c3134995d197c905e4ca492574347233d80d924736126c8c5f032521b251b2c86cc49e2a33d819f60680023b01a380d540d1b4c09262f51cf81e414c0e263803cca98090a640a6f078da2799475634fa0c2c0f1b43cca29bd30141980197c4ebe126c94520a2a049493150981d315c1925239e189a4c041e66174e864e431102a784c0e2479467b03668194e866812af81e4114de0539065d239dd0e788e7b439f21b501b5606d8036d01c980e000e6606fd81bc00ba484ec0256213000a0a8a064300062082c824a883340cba84b7094684a324bb024a4457809588a8608a9223692fc840192f224a886c3a31183500366919dc236911b688c62e6b0d9a49e3062685fd05e98627259544f3424d90d9293c5467b023ad08ec329d1b348d9b467b019f00d5206a8053f854e82c8096a81e3ca5b60256225b84b960f1b42c8824d91e5e85b2079b29574128c8a6a0d088973519f60d3f0367013c9096068221a6c273e340c68220f32864e44578236d1b8c8dc746e521b501b5606d806fb839dc1bfc0e1e04ed08b6114de0558427ca15100c3032ea1bb686d406e30236911b688b7044f016441e5ea553078da22bc3ccc100547d08dae036b0395c4ade259b02562376d0da80dc6046d2236d118c23ea105d040145d3a193912dc0a8604638958d11b48dc646e3a37290da80dab036c037a81bee0dff0717839dc1c6c0e470394013b0140c8505461b018000bd2a2d84bf7214e412fc0867065d21745105c866802e022b2c115622ef02c0818910c2816164ace8dc6436a0376c0958896e12b1a29bd16c4100511b4a2060463082e85430231c0ab0a23211b50c66023c2387834721a4119ec068003648367c0c948649462fa53d86730cba82d903cd94a8c231f04fda151809e4869e469f233d80cf80d9a036514e0835021a8519ec067c034f01b241b36101e0324a31d8653c944c4a4c050912542164049f4a1e0450b03c79139e8699434d233d80cf806a006cd034f8463e0ca74535a1bf8537836b880bc14244a4092a21b0e06c9062721978325410050b2004450443020b90dac8dae06ef039e80958900911ab045d03ccc1005128e24f9455382ab820128e77473d21b501b5c06ea036b09411088a0886105d0401522ca173848ca092e51df820b944380f1b4284091851b9493a1141c24f312542164046ac916e0802a4a842c801114110c082e46d3a1b500e4c2356119a0ba6926803c79141e2372526f22d9c16d60f364797a8bd8939410050c9ca4a842c801114110c082e436b292bd28348dae0339039e82ee24382497224c511d009194125c8dd746d701c380ab0853811d4079082848930116d60f2f42c8a4a89254210050b2004450443020b9474092be0802a3bf124ca12580a1224a842c808e80088a082e46d3a1b590da80dae070d0438112d61562139e8699469b234dd19ec0cfb067f036680d8a0d970313231390c948649433492499245a24ac4740249412332461828403c6d0a74045602ac278811c368b9a43f106f2096d247802848193948e4079051cf88e800ab08966053b812690dd486d4073b832e90cd00ca751140d9a834c89cf870d21c390da80dae06d38375d22cc23e80a70049a46eba36b80e1c8e861a7c9049189d064e44b5829dc32b0174216541e6608e808fa03c8229291c4490fd48902356122e08f2d22a4251c421e24420200a12650934a3bf023e082e8200a45011b5c06d606eb812650934a3bf0417223ec0f208a4a47a105aa122288f2d1de4251c421e243046eba36b8466843820c9ca3fc44a3890ad0b54210f121821ba91bae86d406d7039dc0e1c10e04804a4278200a12650934847c11d4882e91c9090580f208a4a4831096b02df11308200a193916ce21ef0417211f00934a2054375241b10b7c06d402e31cd5863308be4325423e80a70052611d0015611c348e1b438721b501b560dae06d3837dc1bfe0e2f0379038d81bae049a45b383cd945ec0c4e430a01e6516f68e0e479623bc11eb28fa11b5c06d603748375c47c0040151f2a20b911f6049a45b388fa4123c978c4455879984878792837203778d0dc231c256410050dac0dd70417223ec49748efc118c08da46e321b501bb60dea073b812b1150c5fba0f208a4a11d428b611c34896e2287114046d70375c0934847447111009473ba1cf90da806da037501bc00958896e1188216a918a429bc2ac412243c9415610a7232ea080285aa08a0236b80dac0dd7024ca126908e823a90417223ec0f208a4a0633028991a96867c034d09cf824523128633019290d94867c06a5814450a64055842a00792831808d71470a192a0ad20aee43572357d19ec0cfb06cd01b14194e8c3b0c4d1009473ba39e90e7c86d406d701b681b8c06d603782377863301929144c86ca433e0d4b8200a8de4096c892e422c81168105c84ec0433810c8503412c9129413b0282c100511b488db44630231cbcb43c794646859011af240251cee8e7a436a036b81b8c06ea036b08d580932849a4200a236911b684320210882e91aba29ed1acc29280c6005340a23231a467b231691aa22dac0b223cbe126ca33a11a08251912b4114046d70375c0934847411a30329d463ea3450d410d9a467b035280f249028463d0d1e4348219f00d0006a106cf88c7c653c3278466007905199a23e8440a8b7b0f33114046d7040a03c9429280c6005340288a35291a968cf6033e0363c0d94064a4647a2d5c63d441b50d8a8cfb069b2317830f10b983c82292814ce1442115e236e0d328c5e1b949741174d0526139f06a002309021824ca122016ae3cda24e43cbe20128e77473d21b501b5c06ea036b08c1c46088b6216ce0b6b02e722e68200a12650934890e20450a4a0533819290c92854e431803358653c365d19fc0d37139f06c55177a33ec18ec5f4217dc177a194e90cc0bbd0d874362a33d819f60d9a06cb14e0853784ec842b84668bb184668673819e00aa20aa7055582ab819dc0b9b02e622c486c3a49cc4ff415a5115415e50858119a0800893644cf813481d8e0f2703c82292818cc064a4364a1b2919ec067c03470352c128c88f6144d06c949060d968200a193944f422af515b832e91cee86d406e301ba811b488db44bda1f985d3a19390c240c2603f8a22ac0b0c933e11b70ba75150a2f2c0bcc060e075d03f1c1fd687ec5133a1824116e08c711348f6e8200a2e9d0c9c8cba4ab0039dd1cf486d406d7037181b9606ea07150399c0dac08da445b8118812f608c7049721201450a082e44d3026a80bc40c6e0a31040145d3a156415740abb075301f900f6487dc47df26878c1b42e9d0c9c8bce05e7819601d7e07e603ff017801fdc8fdb43048897c44ce88b7046381ee1187c0a0f31150401446d237190da80da706f5020b9121c130a0c44224f07f3222ac11b68dc646e3a1b501b560e2f071b01cc40c3405810b0d04ec031005059103237191b8e86e4436a036ac1b5c0dea06fb837f81bae22414463888f8261427684446092e448787cc831c10dd88a0236b81bae049944bf012f80ba485584394a1b6870fc38790db0372a228a312a174e8aff511382f7c2f4c25f82e942bb924f4357e271c273e174e8afa45fd8aff8cac091e90fd8401867f0365c32542d5c3f4c4c2091b41388138c53761cee873e436a01b680dd406f10378012b108b0047c025b22e6c24d4369d0dac86d406d701ba80e4c0dde024d2841c5d3417d030cc22a846dc126922ea438208028b6b024d212650ba48424048f2169057d41084108e27ba084224ba26a212da1b4e86d6436a036b81b8c0dde046da1158256419390dac941a46d7017181bbc0e7a087025dc425646784200421f810ec19f60200221f90b44285c78dc285c74bc285c3b34285c3c04285c3d3424d90a580ceb0a9d06800d9904004437810f040dc82990cbc286c517c1001126c867a0347077ac40dc7c8809d49de94313213a50bd805f80bbd068e468fa33d819f6069906bd87c88275418584f341b38da5c33dd0cf81a620bf0189a0cf48cfa467fa33d819f60680034c8361c0d9c0d7e027526d2c0bbc85ec189d040045db03078183e0c4a46c3a1b151b1c8cf6067d81a000cf40d3603440206d09d4841c119d0c1f189509ae022807768275486280ab09560070d238790da806d806ed8372809589e204df1a12c846dc28384296a169422083c980f8c8a1605b5085f941f43e3a13ee09af13cd040144172369d0dac8daf436a036b80db00dee0382037781c0e04ac450d8285d0a54329d0c2c09e64312226bc0c38177a42cc859e10ec206e41b2845208028ba743272269813540eff42db0731009588ddb437721bc10da80dab036d01ba80e080726037401cf80932851842e92247918d465620cf48cf60d0520fe428f10e04ded8259d08ac85151496845208028e9e108a23b580f940f9703c903e180f880f260417228581b4e86d646d7a1b651ebc86d406d701b600db40dee038201c981cde0dde073d0381c1cb41fd602562286c423887c644ad016a816cc0c1607c7a7c84fc5c1a384a342e9d420c90e044b3828bd0be40a17137f09bf145f0401479303c19105c85b606d3a1b590da80dae03750377821c0849a44b384ac86d3a1b59283486d406d7039bc1cf4185021c10401440f820bc1f0c83e61156839641ec0e9e076b20f58525a0d983c901f1041b287ca07cb83e39142c0a17045583d791e96a0e41072a16a816cc20371f1f20d441690c07060b01f1916d40564105a22bfd16f611431c550a16050b8f4a878323e390b6c08ab23650a160f030b7b08db9fcb82002206d419233de0cf48cfa467b033ec1a2c0d1f25df067c035093d1867f881b850b0f6f850b07b18fc684008939869983752375d0da80dae03700376c0dc804ac44b51fd787ed03f5c0fd287a9501d8f66887022e991b5c07264727238180da80dab050d8376c0de417940256211f825b410053f6404ac46eda1bb91bbc86f0436a036ac1b5c06da06e301ba80e080e1a072301c981cde06e1037401c200dac0e57039f01561141c1fbb0417220bc3f7a1fd6101482e990b540b66102527f68182c207d050b07f70787c292c0b2281e61a2c91d23f050400449b27c410938093a049d8131440da206a44cf813a908ec80b20800855a1034857a850b2068823b1aa28200281751ede84760495234591a348cf6067f019e81a6e47ba409c04760495234590d188d1a467b033ec19fc06bc06cd01b140d601f820f2187b487f521ed93c6c890728a10fda07eb83e7c1d540fb7079781dc81e1c87e9450b0285c14960f6643d4a7f68406e9f224f90a1315018447c519f60d1f092b880c03f0414513ebd06bc4f90a33d8a29410b840dc24a9354234de0c8047b63fb41fdb4327230583ff605d242e08614140060cba465d831a816f4064c486ea1fc00fe40fba03cc83c3d0fa20ee703ab018e40bd40a4b050b0285c1ece87aa4d93047c527981b4b0653a33ec0a7c0da619b70ba7463f017180c98848e0635814890bfc17a60b540b66050b0285c3fb80f6743f801fc80fdc8fba03cc83c3d0fa20ee703ab01ea90b808a4b065d86c9823e29b4b0653a33ec0a7c0d1f03550495c0a9c8a6a0f909f5e845597648fe687e88fe781fa111560a162ec90ba745b502e990ba49850460b818302f4c11041e1e8a16045586a9c46b42e9d0c9c8b7605bd02e5816748cba4317031f819cc8c974291217f04e5c16d811f6126a08028ba7432722698134e09aa028c228fd18d470e212b41de24284816a80b6c0b6a05b307d093f1e9fa6477fa11043cc47e8c0b221f8e1ecd040042c883e7c1d540fb7079781dc81e1c87e9421c821ec215c881b44c3829ec120c046105c3033dd39e625ea0b227dee142c78820cf4175b103709364fc10781d0d1c8d1f467b033ec0d320cfa3ef90d16468d233d819fc067a069b87d90274c1e601fb40fd707cf83aa81f6e0f2f03b903c390fd28a4b0f9087c883c409c58450b828580bec07a947b3217793eb289af2ad1040044e3042940bbc974e103706400bd31f5949bf8125112548906353309364347036680da20946492b86d2c120c0a7b024a21a3119f606aa03628153914d60ca745c38187819b68624431e030ac2ef424d93e20079807ed03f5c1f3e0eaa07db83cbc0ee40f0e43f4a7881142e0a1603d4a3d9914961f1a0f9087c8838b090c20d93017d8128c925702ef224181856049448ff90d183031cf5849b21af11af68cf6067d834581a3e781e08008439043d8206d28a08cff4303018200d000d7e0bbd1eff4f8307c280882078c077f1f09822087858f83a11043b143058f82c1104783c11041dfe0e8e0f102285830b81e06080089364f0c87b803da88816025101d240eb80ebe0757a7881142e0a16074ba3a69182c1ee80ef8a1ab91abe8cf6067d9209835e235ed19ec0cfb06c381b3820c2166221a30400449b2103011bc08df03bc81df00ec48eea460b0292c3bee249e3d8c0eff03c423c1c1e2c078503c607881142c0781460b077fd0d5c920c1abf1eaf420023ca81f3407d603ec07881142e0a1603d323d7d182c0a4b0f0021ab90d628cf60340019e80d3810a50275226b840dc10013d168a9b02a60495d0d1c8d1f4348233d819f6068003570361c1af60d9f0f4987a543d36855a055b0aef8f21877b41e6e10c20f10228583da43078183e312e0bb80f470f10228581ede8c1608f8a15842bd424d93cf885dc07a381fd93c408a1607b7a305814961e6408f8a33ec1a3e1aac128d0400449b279881e6e0fea03ef07881142e0a1607ab21ed1182c0a4b0d930431021841b4b04a327990103684820852a78bd23a41a6611de056135470400449b279510ab40ab60577a1ab90d608cf6067f0292c0d1c0d1a0d678494849b278f4128c868e468fa1a4119ec0cfb034001ab81b0e0d7b06cf8790d183e0650060b109e8ef686d2c0af48579462722f5cef7424183c6c1e38467b03458f0141af01b3478c6183c0c1f060b0292c2400312a3bda1b4b0525812510d188d1a467d833f80d8a0d3703580313909d284ea42bca2fd80bd8177a0ab08e1a470f21b500db0179906e508db8200224d9133e04d003a403b1c1e4e0efe479b23058149604e8434ca34dd19ec0cfe034703468128c925704830494869ba6a8424a4292c24a416f059d43e990800857a42bca77c50ac2056c208d0bd705f785de868b2346919ec0cfe035e01ac00af4857942b002b5c2ef4303c0c0a177a08b8251a187c3d7e0d0c8688467b01a001b340d8e39cf0581161d1cfe4eee9dd88da5a4b80357433d834742ca87ddc32e90b7c74ca1a6c91bf119d0ba74327274c43b4a8b7b04b5016f812ce0b970ed68750439cc8dae073d01d1019748ce64edea12690dd48dda436a01b680e540e7602f4a45b064d42e9d3b6c05e9439521b501cb60e6f3b1f0ba748b602ffc19348e6f436a038e81c7c1d0538c5040145d3a269c13541cc44df1a247c3a121c1208028ba7432727631134c09a704d502f283988891f0e81a36b81cf41d08436a01c101cb60e6f028c231a819748c7e064d218881656306e08029d844737a1ce10da80dab06d381bc8eb841005174e864e4e9ca31a83a820c9a4ead236b81bcc0e4f073d01741197485c60eb5817a51cb486da036c8756c417413a5194e92e00d3313c60d1d040145d3a17f83ab6082e46d3a36a90da80dab037501ba00e100a3f4291214580934123a08fc750a08028ba7432721b580dd20709071d81c801cae1028041722cb80bd2847e02ff02fec0a44848e45a5a171819748e77436a01bc408a812da174e864e463f01900197485e9473d236b872bc43750c988dae063f019041c960e4f02e505d085d3a2ef80bc40c6b0e948193118fc1ce33a4104014737a1ce10da80dab06d381c14105c847e39e9040145d3a1939193690bd02f907440105c847e051b21c110e0c86d406d7039dc0e8053fa0c9c8da7436b21b501b5c0e7e073d14fe836a0383c37d08641147f0b9705970b4b837481c24147c8a3f4320848e8200a2e9d39a889a704d506f0139888b3b048f9bed830405de84df0a36833e0d278200224d90cf4068103470206d128c8482021c815b8117e217a3696313a174e8e570e5405e985d3a19390b7c0cba473ba39e90da80dae0382039bc1cae05e946359c1886d70e7a873b8cba8200a6ea037be1bdb0df2a190039961caf0e5e90e0847d012692f3686ea450b01b502f325da21dfe88fa024d26f8d2146375a0b6c0b6a1e1d0dae036b020b908fc0454025b21bc50de486d406d581b801bb60dc7070d9c9585bd825a80b7c09670e49872a11b5c726608028ba7436b01b700e120712039c84375105c8c9a42ff0305c147e856605158426837101b901bbc070e046b267982324100516d40b6605cb071890da80db606e301c401cde08d6446da1598142c1c8202130708c41742e9d0c9c9c73065d21cf11cf48dab06d701ba00e101c6d4247028ac0a4485fe192f1c6a064ba28ac38da8dae03710464837481c24091c1482174e85fe08b621d111b5c06e903848123829142e9d0c9c8dcf0707839dc1d0c048e0291232e90c00339a08028ba7432726fd516d40b6603cc070dd0da80da706e781be41c1e072a073b85e64105c848e02f4a11f8137c0c6b051b21c192ac08dae050b03798139604b64291216f818fc32ea08028ba746e301bc40e080e1a0737839f80ab08a160e05017a518d61c180e10828d908fc04b2041722359354a36aa19f4206e08028ba74327226f80be405f404172325d199e703a08028ba74327216f812ce0a3644df017c8105c8c97436b231f81b5c0e7a197504014327239591cae8e5a46d5836b80db406e8037d01c201cf406d902470272c105c8522423f0115018fc1771096d040145d3a6f7c37ca89a704d506f0116761be8436a01c100e4c104337c70dcf07078123851f42e9d37b617a608028ba744d3026a8517c395d37628dae050b103c8200a2e9d18d61bc8436a0369c2f32082e423f026f8146c87054707236ac0db0073806dd0326d0be2109a174e87040393039bc174c8c9b44b3817c851b41005174e89a604d3826a81e6e8641051fa383d0e1286d406d701c1021c08967145f072a472b2395d0da80dab06d7037180dc21b7021c1040145d3a3ffc0ab20aba055d81578157c05e8075303b7c0f2c0f9b07cf01f890fc80fca07e703f3c0820082602f08179032ae07864d10a19e4362a8a0e02a802a98142e0a1603d421ec914961b6803ee22da815f48e2a4715a1c590da80dab06d701b801bb60e7706df81b901c9e10e042e926dbd128e096a2ec9064e425621300171e08d6465d22de845b42ba808820c160d9306d2c16be1b4c0dafa25b8d1dc12b11bb686ee4c9c21b501b560b6606e5837b80e0806e8037d01c2011fc09bf02470272c146c8c960a450947369506742137064e47dda22b816f6111c4cfd22d980e348e36438e23ef90da80dab036c0373c0df20e0f073b8371c1c9c074102470272c11ac85d14291222dc0b820639064b031f819748cbb0667a329d0c286c7e1b3486ce467b033ec0d3211f144d704ea829f0187824f093674d4b8336d13be04ee0d50233d8368c68f00fb8850905af8305814966c3a2cc41892359c8674067502a6c194e8d9a46cda1b391b3c8d9f467b019f019f60cfe0340034581ad40cfa06b381a4024720400449b224a9092884740d69840f132e80dae038301ce435ca8a9e0d73a31a82d78895a252f04821037064c428e05198200224d90ab08538029c844bc11b488b70d6a81ec9354e896e04a3223a80b2210aa103708c70d6219e6849b22d981f7c8476048309468d34069f1355085400d62012b12ede8e1e436c03728cd7419390c440ddb437721bc10da80dab036d038681cb60e6f037401c200e7c0558429c832e918fc1aad02470148114540c1b192f0b6632c705690483015e524041252351a04ac4377236ac0dc211920af4920212550cfe1a350d16034f027a90a940a6a024a224a9120e08ef215d09870483025e91a4c8d27467b019f01a2c0cf7091c8494829c066b90c9c8dc646e3a37290da80dab036c039dc1c6c0e1e02ac21508197485be0cfd0fbb8327223691b8c8dca436a01b601bb60724073b838780e5004ac429c015610a840cba42df02e990ba28b660b95064e4311025b80a821a2a02ac229bc0a721a47046d237190da80dea06fb837fc0e640e77074305fb909d80cba44bf031f819cc8c360310a1644140c8626427081b1519f60441237108c70260025ec0f649a3b42d502d6c20788fbe46d701c802d342da8cfcc1001126c8591093924308218806c5492b8251924720cfb03460357c12548579447502b5840dc387932e886d805b502d981b9407dc47df263f046d433ac149c67d60c40281e180e0609057d87dc82562231c46d45d046e54371c1c9c08da426005d1846da4cf82c2411d8493414f818ec06494364a365919ec0cfb034701aa89af4329d0c2c67f2126c8d9a46cfa33d80d00069103480251924ae047609630c5f2b0905ca0ba308ae0b09103c457d236b838b44c20a6ec14240c1419d603ee267690da80ddb073b8402433ba8dae037201c3833cc05b033c90a160bb788da820021ec932c8887b021c853752610206e0c440716072f19d78311038a81cb60c1a15f70aea02d88110432c88a1602a00671120128e77439f21b500db40dc603780236911b688c70bce04ac8cc6266dd118e08da46e321b910da80dae06f5039dc0e4417ee448d0b6e8cd6815611c348e1e436a01b601bb60dca025625e7046dc19390c4405380537814e409588ddb437721bc10da80dab036d036f81b8c071a039081cc01c7e073e046da1868197488b64583a1644172c0b6e4321016a5090212fa08ff215809544193932d6197402ac214e014de0539025621ea1225e06f04cb1823690db40fbe445b81cf81974856908b4a19a0135e188a430e1747870d238791c3e86d4036c01b681bb60dca0394903284a38231c11b48dca4897a1b60bf3c38782ac45cd03d9419391bb686f0436a01b681c340726039f015610ba4853902e30cba8c6422838155c055005530285c142c07b24c9601f71182c1949067581498c90c16d832701924431101ba91bae86ec46ed241b10da80dae036c01b681cee10e0472f839d8c96c18881bb686f0436a01b680e4c0e5b073781cf80ba48ba6460d985085b582be91c548e2e436a01b601bb606ec024d2126511f45dc231dc190f049721ba91bac86d406d581be41c1e0def03828272c137e0522451b218e40c5c127b191f08fa05af063ed16ce0fbe4c82012b10ddc8dab037d01c20c7ec63f031c604c2437b236b81bec070904e597d5845b9805824ca5d750dd486d406ed81be41c1e0e6b02562272c171e0b8e06438522848b0243c1f7c98d9447d024ac09588ddb436a01c980ba485c102c8815a424e48c3e06c3a33d80d6406b402c0058c8c6821b501bb604ac4bce03eed16f604b649a505848327237b80e08071a0733826fc146c989d18dd064e4bd585f1930948916048783ef909588ddb437721bc10da80dab036d036f81b8c0dee0382038681c54071a039301cc01cce0708074381cf811b49009045b833ac310e179b45b5816d80fb88609028486269153c16bc451b814650cc80cc705838fbb8327218880ab08a6f029c822d9137e0cba4637018680a348b07451d02e5819cc8c3602c8815a42ffe189a0c9c892b057d01749174c87dc42e082dd816ac060902848149830bc05584537814e40a2807a8465d2337c147e859102b48138430d48cf6035901ad00b002c6a0d3206ae06c381b24139e8aee431321929135e0598030e041782ef42a7822bc3eee10ec087e28a1185502ac25af10a3c0c6a0c99064e429c828b819748c7e0c99064e464da32690cc80cdf197504b1128d0ceb0c1a85e6d125c8b6b05b381ba91bae87dc47df21b501b5c060906ed81b90095888da4463822dc0f648a0f300b17fb436a037180dd40e1a046d21265116e05aa05b582d9c0fb88fbe4304814240a4c1805025621bb90de08dab036d01b840e10073e0804819390b22046442a00156114de0539028a01ea1197485204334018e40c9286c946cb233d819f60d9a03628329d0c2c313a118e07b242c8815a4187c127246c3a33d80d6406b4214d0ddb06f501be41c1e0e770256240240a8217ee426005d7516d617e50fb9064e446d213091b948b8f036c032e91c3c05390ab10509060b05f3d0e1c8e1e46d701b601bae0dca024ca23690b5408c703d92272c0a4c1272429121b150c720cfb06cb06498327215610a720514065d228f9171e09cb4bb784c283272188811b68dc646e3a37290da80dab036c0376c1cee0e36072381cc41c3c07280256240240a8205584537814e41974861a05c7816140b8017460c9c88fa029c05e7011b68dc646e3a37290da80dab036c039dc0de40e1e0804977484570fbb824d245d481e410051b4e0ddb041721150256410051b540705041721088084228be1596109a0c62177a0802864e446da37191b8e86e446e521b501b560dae036c0369c1bb60e7703790375c1c3c082e4804823ec125c890f0256214e00ab084b642a1016f865d4243c2564231c0a8004ac429c0558849b214b820301e9a20508dae037101b9008c8235a126c84c602620946837521b50707c2de865d441b024cc5d54200410010d4006bc02ef242680c22137c13ff0c1e060f862482c00b1f89f885050ba6c18c42ce413682754192917b6558608008494449524e0094ac1779275206bc42bc233d83574452c62741b6039442dec8dbc33d80d3213a608028e77473d21b501b5c0dc6036b0236d115620ba080089364b56a2618151e054a02628261c2d68170a440b01128112c089703ae020182e34971f42ea02f581854500a27928cf60364819290cbc4f3a2e1a13c9467b01a580d32069e06c381b2409e80624432524f310c6052f60ba84f42174c90c7197512574347234791a3e8690467b019f019f60680068b01a640d5c0d87036481a281af60d9f0324a19290c5c16f445d5122a8200219391ffe1411460f01978194e8668031d0418518ec05de42c801f110fbc855a055b03a9c0ee007ce07df81f851f8e07e60202810200af0048607dba249d0b640474027523ee913560a1f08042293c2d800cba473ba1cf90da806da038201c980de00a364553814e00ba48b8e09590b7a029c8438121ac28da0c9c854102a1012b1197486f0436d073e836a0e7782002134009a20748092ba30f8219c347a080096a742020203c175c05d92b5916800b4505a542cf48c1f030882ea8175e06244b04a361d0d8a8cf6067d81a300928892a447515e08200224d9112c089703ae02018080c144e0ad6230e823a04c4e08008936460f059e9112c0897040301018289c13192b59040042ad01014081005d602ec14ef8200249880928892a4b2f223a8289c1609461d04c201036885a042d82158275a863a0b30a514919ec06a004ff234e81b3409d6430b0ca7831221b1519f647c62c4496410b2a053d826ce0ca7462f95d984f521891209234fa0800893649ab84cc025ce12d309ae82519283a09d644830206d09dc041e09ff84f300bbc862449e306bc89ec058d90cc004f00931a34e919ec0d4e0364829b9143c192a126c94f60b0da33d80d1c0d3a035001af00da2094644eb2177921340a7b025c825d80c2c05004653a17e866dc58012c2c14f60b0da33d82bc08c2a2c1106a90364815390c94853e2493040043300582119ec06c9032522f58279808ef0b04a4c2026268856103715cc29bb09364347036682bc089464653a175009724a3a080089364af5a4cc0128c8482025c8241824f015f0467b019e82bc0881b42ea01078a0841b2425d606494325232f89fac53d826ce0ca74aeca31782bc08cf6035484bac0a9c8a7b27ad0936434701a800d780946484d029ec96bc19290d9286ca46cb233d80cf80cfb034701b400d54131e0a9d0400420613bc82002203c081015bb460f0307c0ca0062446c3a1b1519ec0cfb06c781a301b2c049449c0064982002177924c406bc46bd2125119ec067c042d0241c10ac06c9035081b2020404e0608008fff0abe215682b3414dd4268013440e940eca03ca01e701e768f3e079f83d182a9c95542b210400420501d700bbc9262035e224a919ec06c902cc864a820023ffc29ba899f0268013441d94079c079da3cf81e8c156b2a9d064a4364a1b2919ec067c06cd01b400cc4329e08008fff0a77a267c09a004d103a401d281d94079403ce03ced1e7c0f3f07a3055392aa81558429f0559d19ec4df61b340ca74ab10192908ec4f160cbc13f8282307044382a1b501b560ddb073b8386c20e64c8e0a9c86a9467b01a809e8c24d90a8c04ae029b024a92a54345a126c9540032521b250d988cf6034001a380d400d1b04a32125114f604b913f709364317054c012548d164346233d819f6068e0350036680d540946453d813f9264e153a08e80c5f0a7ea14c80a8c1526467b01a801b34122709fd0936468b0361c092895180653a366d1b3e867c034001a840d2009fb425c8946849b219390cd0061e0312213f90c2806a143cca19f026900d1e08398251912dc04ac45bd822b8096c86f1437a21b500db40e7703a104024199e32ea29ec0ca7429f018780a9c84fe493986a9849b236691b3e8cf6034001aa40d2052e2080089364a6f22058112c089703ae01779251c06bc46bda33d819f606c903670192918be329e29aa0400440da19e9246c8cf6060f0307c1b0e18920800893642ae03f1828e494b9462f8514919ec0d9a0653a14f82978054e42570299c14d4092a468ba34690cf80cfe0697034dc137413aa0d548cfb03461451862f94b684a3229ec2a7424d929540ca746cd2367d19ec0680068b01b240d2004944a2a0649849b214f80c3c14990495234590d188cf6067d81a381a7406a0035501b14128c854e4a3a06248a47233d80d320d4e03548361c0a9c8624450f029b909e213aa126c868e069d01a80128c947e09b3a1891259286c5425c833ec13fe8d3604eb213b8275424d928e8054e4355233ec0d180d36024a212e4215027fe24c6046113ff0936432521b250d948d96436624f1519ec067c067d81a000d1c0d3a0350036681adc06aa03628346c0928847604a3229ec0972054e4a2a8329d0c3c12640c4906610b350946448313f5868b011d8495410012188206e0ba80baa05d581758175c13bc0924048d80928892a4a16a1001126c8406048385075095c1432032521b250d948d96467b019f019f60d9a036801aa8920c317817ac13e609b384fd4324c1001126c881b444b0225c251c0631032521b251b2c8cf6067d836680d8a0ca74615141182002101809044f5a1b4e86d6436a036b80e4c0e7a20cd0d96467d81b14187c189208008936492401251125488ea041d84f590972090609ffa2f58185413d8032524a3897144b80653c4fb118bc13e60324a4fd50c3c06244362a33ec1a6c13aa194e8c7a46cda19f036442f580bd811c20c950cfe069b84ea82002192927c086cc441d81a009e941b251b2c8cf6067d836680d8a48aa0c948bde4365219f036044df849543ffc1d548b2b1d6d0bd606159355849b249b84a3415e92294313a1a3624aa187c13fa187c4a320d9247d6279813132519061e084d24330653c1a800d78109a13ff0cf61b0f06c94366233d80d00068e068d93b2849b229680a5c13fa08008936440b8237811be04a103bc81df097dc495024c0125712550bda05eb81929239e313a0c928bf74364a33d8360c10010bbc8d7e4340033fc271a0561103704014870236b80dac082e44558236d1b8c8dca436a01b601cee072821bd0daa46d586e8836a036ac1c5e0e36239906d6105d0cf60d3305de435e235e919ec067c068b01b240d9006494325216642700249e18f41926120e31ea19ec345a107613aa0d3213aa10ae13fa17ac0c2b02f6019290f4c86ca450b822bc0cf808db46a5837191b8e8511036a036ac0f748df706ff029bc83a414f80c3c062446c3a1b1919ec0cfe03470355824ae153a1a748d3b467b033f81b0e0d9e24510cbe05358192913ac86c9467b0d3a86d586f283180ca7836a0dc682de0b36865d22de80b022c1e1bce86d80e39064e46eda1bc10da806da073f01cf820120cba45bd0ccf888a0dc7830b032fc114c12c6142e08af046da37191b8e86d406d58376c0de4131f0959068e4348233d80d000d8703648367c0c48864a430f032f8653c1891239e192a201215620d628680034e04ea85bd84b6849b229ec0a8c094644af0662861d04c4d0d928cf60350027184ff419250c9485fa031d027f90d4086a1467b019f025d68d9b2493067a467d233d819f606c90975a1b38926418a00ef8064a491ca1b2519ec19ea24c4249e25e28bee0324a1b250d988cf6034001a381a364bbe24a81260092b84948653a18e866dc12e82a74361c0d92062445f70649896f8189117dc0c370324a329d0d928cf61b350d874362a33d819f60d9a06cb0329d0c741926097227fe1036890604750946833d233e919ec0cfb06c381b240d9c06244324a19a4653c4ae919ec068e06cd0495c194e849443462346d19f60680036281b300c4886690c930d1606c381b24092886244324a495d0cd206904653a1a006cfc24d90d1c125704a3212e80a9c92700d550400449b217790d788d7b46bf233d819f60680068b0347c19fe1257091c812511254847604a32120811de206e1b8c8dc7436a036ac1bee0dfe21ab053e030f027fd0d4086a1467b019f01b0e06c906bd018910c948bd60bbd0bd6062f049e0653c22bc1b8c236e115c12b21b2c8cfb03629272829f018780c4889ff46c3a33d8350430f80b22189a19f60d5f2475068e468fa1a4119ec0cfb03400361c0d920d7b06cf922c84ffa13c04eb4492118740d1643462346d19ec0cfb0340036680d8a06cc249b093642628261c4a341a390d208cf603400361c0d920d9f0312219250c94863a032f0ca7868b2474d1a369226434002f580d98192a126c84ae04af015390a7c0ca7462f113182c8857a8200210e8087c206e0cf48cfa467fa33d819f6068006c381b240d9c0d7e03252177917ac0c5e031221878653c34590d188d1b467b033ec0d0006bc06cd01b140d9805de4312219290c3c0c5e194f0936468b01b240928864a4262818c4128c85de468fa33ec6bdc33d819f606bc06cd01b14858c2e9d17ce47d20800886e043b881b868d233f83584125123901b1616bc057a435721ac119ec0cfe035e0365c0bbc86310c950bea199f0c2f026f04f88200233e81a6c10a5103709ca0a450ba742b202bfd15f491cb05fd85e98200a2e9d0c9c86220212816150be80666027b061a884184240213286864344233d80d0006bc06cd03638858c177919ec1af20a7c329e0c4891451b2d0c770bbd0c5f0c9505810b090ba7457fa2f7c8a2433ec3464319808f02cea0b6204410324a13a91a6e8cfe1b2f0cfb1a1d11bb0d950cf60d9306c4433e0d6e830c0ccf867d834d8274c3729225e86d805bd01ca05d341005233c8b7b087022e991b5c0e4e439421b581bae0dab036c01bc81b9404b6423e020b9110c08d6421904998200a444d142c1193444301114105c86d648ba036b81bbc12b2230e106c02e9212650e4c8728436a01b601bb60dca0256225ec46b4100522f404ac46eda1bb90da80dab06e301ba80dc208d6424ca10c82324130012fc08d6424ca1b911b5c375e0c9c8da7436b21b501b5c0726073d043f087042e9d17f405fc19cd059102b483058088204ea48910579881d01269143605180901043011b5064e46eda1bc10da806da070d01c980e7c055845d32174916f444160982110442ac22de81c3e8ba6436d072982bca1b1519f6357e09d48c4e469b233ec362c16042c2c412025643eed115e1ea20c9c8dde03870393c1cf410e042562174909820b8f02ac2333865d42e99214837fa0e1c15621854198a223a15620c9c8dc646e521b500db00ddb073b81ca009588cba45c785d282bca13a50d6286800d39064e466f8439c65d42a1c65d41005174e8aba02af03eed16f60ba64867858486d58e368327243cc174c85d245bd0441009588ddb437821b500db40e1a039f015610ce432ea0c9c8b8f0260832e90ab08e77436a0e1a86d70e4f82e922de8171e32ea0dc80dde0727811b1095884c00ba50726439421ca50da806d8036d0376c1b940e1f0256211b112fe15621cee873e436a01b681b8c06f0086b846c8727839e820122e9a174e8e57039c817a50c988bfa193704c009590dae0e0d09da13dd093644af812c0331441842136313a214838da0cf806a109fd0d7b467d86ce855784025173e8e77436a0726865d8cba833d2430084841a3921068cf6060f0307c815c2e9d17be0be61937053e20cb053e09fd0d5a46ada33d80cf80d8706bd0366c20c2428a0910054409850400480289368200210e082fc30f815ac429a13ac89de09d50580163704e209d30dab1c9d0dab0e0b109e460f8426920c6329e18948626460f033a8653c307c83ac1001126c9087040da22e8087004664838813184a3419e919f48cff467b033ec0d000d870367035f883d424d910f4106f0838894683472347d0d208cf6067d81a001b0e0d7b06cf84184194e8cea0831818991874177a13b413e6099404cc095904c4022f046682630227c467430f831341ba91bae86d406d7039dc1c9e10090ba5093642508ca78675030a8627419d00c3c189a10f4206e0d788d7a46bf233d80cf80680035701ad80d700cff20a70cf61adf040048268206d0ac20b36420c857a8200215b0167e84280af3067c0d8906d41bb705de440da35f90d0033fe12ce2e9a0da80dae06d38375c105c848a09330e7a080490358200a1b581bae082e424484998372037781c9e08db446d21749174c84c004b504ac836a0da786c38c4a829301828275410050dac0dd7024ca1269091208fb105d0a0f13f7053e030f0500830b029ac4f5412b108c420ba185627aa0a1814420a1013ca0c9c8dde06f301c381cf4100902ac22a18150e04ac465d2115811f405be096d10010c9d0400449b23ddc10368946467d233ec68fc33b80cf032ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21887 25982 == neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21887 25982 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 65, 76, 79, 85, 90, 99, 113, 121, 123, 145, 155, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h65, h76, h79, h85, h90, h99, h113, h121, h123, h145, h155, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed33.L0Data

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
theorem Packed33.L0Proof : Packed33.R5.H1 := by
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
  have result := Packed33.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33.L0Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b42 b45 b49 b56 b60 b61 b72 b77 b84 b96 b103 b106


namespace Packed33.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 122)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 60 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

end Packed33.L1Data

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
theorem Packed33.L1Proof : Packed33.R5.H2 := by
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
  have result := Packed33.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33.L1Data.link m sz extraU0 extraU1)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L1Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 154)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 12 1 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed33.L2Data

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
theorem Packed33.L2Proof : Packed33.R4.H2 := by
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
  have result := Packed33.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33.L2Data.link m sz extraU0 extraU1)
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L2Data.block (CertH5.Sinz.extAssign p w) result b77


namespace Packed33.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 10939834499) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 78624276406403) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 86321394720901)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 114908697059469) (leaf 114910844559497)))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 47830836387863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718))) (.fork (.fork (leaf 1253401) (leaf 18143619751945)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 25841275035655)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59927477723179) (leaf 59926403915789)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 103915460059277) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670)))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783085)) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (.fork (leaf 4362543153) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 17248559293) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 130306155323533) (leaf 121509793800333)))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 123709085556937))) (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 140848787191137255437123730)))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 119311441666201) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (.fork (leaf 69825364353055) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 144476007394360208863641758)) (.fork (leaf 141302345490649) (leaf 141302345474265))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (leaf 59930162520101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (leaf 135805190037671)))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 69826572574823)) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 149311710749391465442230478))) (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028021) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 136905775440087) (leaf 140204310192311))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8523833451))) (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (leaf 4227361))) (.fork (.fork (leaf 4325665) (leaf 4227365)) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (leaf 4309291)))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (leaf 4227381)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4227389) (leaf 4260159))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4227401) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (leaf 4211047))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4473221)) (.fork (leaf 4407687) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4456855)) (.fork (leaf 4473239) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4440485)))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407723)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4407755)) (.fork (leaf 4440525) (leaf 4407763)))) (.fork (.fork (.fork (leaf 4473299) (leaf 4407767)) (.fork (leaf 4473303) (leaf 4424157))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4424161) (leaf 4456929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4440557))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4555257)))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 1531915))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 876555)) (.fork (leaf 1925131) (leaf 1138795))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 10200743955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 12080021523)) (.fork (leaf 12214255635) (leaf 1597459)))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1335355))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (leaf 15033172003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (.fork (leaf 11677425710) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 116560312827956) (leaf 14698315828)) (.fork (leaf 123157382692916) (leaf 12080537652)))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (leaf 876603))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (.fork (leaf 15772336214) (leaf 16309207126))) (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (.fork (leaf 16309289056) (leaf 1990763)) (.fork (leaf 1925235) (leaf 97)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff1100212d40e4c074403b901dfd0f0607874329048643ff887d908ba048b039101d0c0ea8875703ada19483dc887010afe21f14392a1bb839a01009090e87ff10ed210540924039003a401d550eb0075c10ee2155c0b0e058801d02193c0a1804ec02ef210383a5a177ce0fc1ffc438621d54301886503fdc1ffc43a207f903e5a18990d3887204396a1cc03b52187827621558276085dd41ca1db60b10202403ed81f780bbc82e60bc807ce03ff218990cd81fb04378877e430d21b943ba81e210c2486d50e90075803ae218983ff886a40ff207fb03e581f304306076950c381ffc415c82200fb5073410d321f4d0ca40b41432885b9030181ff409d8214e42ef81f7941f421930edb07ff022100e400e4a0738439d01cf409d885de0ffe2183439681d200eea07c903e5a1f380fa604ec42cd05de0276214e8276215483fb013b10be413b10bec13b042fa215042f201cec0eb085560f0881660ffe073703a981fd10ff0217043a901df40f9207ca03fa81fdd094c080142d6820803c101e190a841fb40400a166420681ce50a84854d0b54075603de81f3c42aa076a4259880900fb685881054a69010d7086b9038d02024ec7c8091072c177d0a740801429e840f02ef214e82ef214d839a214b82858193d088c193c0ffe213e422e81d1c0ea4075443ab880900e94a0fa1093a142839fc1009090e87ff1097a10540924039003a201d550eb2202403a5a83e80740850a422306295096218cd094484a10efa07ca10122104828581ffc4238211243a101dd00efe8783101201dd941f420e50ebd020043ff8102c0e580738439d0809041ca202c507d072383a70187c0f8a20241083a1ffc0e9207cc41f401f0941ca83524206875303fb08395073c1ffc41f0875543ac81d2d0aec20fa01d0282e906641620044082a60ffe20f303ee01f6941ca802e41e09fd703f620ec8c21a1fb041ca1fb341d518434faf88309415282200edb07f8106a87d9828601fa40ffe20dc42d581ce40f7a07fd102307f983bd0610d0bbc07331060a15fc0fdc830a0e6c833e0e5c074903ea881950b101d8e0ffe0753105807f482012121d0ffe04150124012480eaa875d03a6a7ee43a5c819503ec6f08308687ee105ca155c4174206540f11fd722ad1c1f03e101f700fb207770397881e10afe1c650faf076842c4207d83ff81fe80ff807f4105407da83f7081f80ffe209d42d6016b40e78073e03ae01efc0ff684b4404f07ff104c21cec0ff29fc20fc9064f010021ffc411a840c0206811080e70850b02ef07eec3994121d0ffe2083424781d100e9007554285817783f761d360ef41843439a081f53f841f0e0aec611240f087d9503c87f083f1415cc3f1481d50f6ca0290f71064f0bd8081b140de04b402ef202d9036812d101347ed03efc12d040cea0265023808803b2c187c0bbc806e0ffe07b403e501f3134ba04b403e2271810d7206f403850187cec041ffc0e4e03c043c281e24409485de02858193c4048077742c4016100ebe9fd70ef91f661012080a03bbc15ccfda418a10bca05e603e78168c0b4e07e44327880900bbc05ff43eda7ac00d3c835042b987ee90caa065902bf816200ca80665033106e003b547afcf22c0801081a20240e5f05733f851fc20ef3064f028581778fd5c155c0c3e05dd03bd01fb40fd61faa03f48610d401684b403dd013b00ecc873403a781fb80e6607c60e0fa15fc0ef607ec0f22a7f68fd741cbc0ec887dc03a581ddc0f8407de03db00e6009661ffa42a107f610afe1ec84d542115cfeec121d3fc282a00404a1c610e32871a438da1ad40d6e06b9035e01b0c0d9606c2035c01b4c35501d9242ce0116d1d081b09022a21238733c74383fb0857f0bd79fdc878999838d7e26be8eb5c20253f527c6a3ebe79163f9605820eb10756837ee06244311a6c490c2c0617019c219547fcc25a10b040665432a81a9c0c488623430b0185c788c193c0bbc07e903e281de80f8c050b03dd01dec3f6a074f0399812d0fd5c1d3c09686dfe3f60858802c287d883b2216103b3c17743c8a85833f511ea23c8b05dd3ec31afa0e351c654fb3a10d00a161f9c43b981ef00ec49aa8435c21ae438c01ede05a086294fc2216e00bd005e902f581d5c0ed69aa8432780b000d7087f2435c87e2905701b3a0fcb1eb50fb281e4909de1b010f64879b8fbea1d0c0e7e82c00d5420ea128c43c4e0c9e077b03b326aa10d7086b90fb9a143c38c005723df105720eba07b243eca0d690f8b875ad0aea1ef843cba4b9c10301e3e0ef67d920aea1de63b1c7d820a1607ec03279f5e82c19c3c86c59ee0866b876683a7012190c509ebf0f9ca0a200a2407bb03df01224091407b543b127c6838221f40022a87d050caa0654034a87d110cb406740df48691c3dbc1ffc0cd8068719b107ff3e7707ff06c5a10e40ca88655033581a1066c47cb90fba876c4f8d07cc11b168654432a81a9cc4ec71f03d5270f60c5087d74f8ca17940bce05a302d3833310ed49eb0034f21a7d06a08655032b819640ca8067906c587af93c8c660e3db81f0b0ecd057209c6075d01b161a63030120c013ad89eea0d6a819543dda15663e0085750d9706d2d0d7206cd0f8187b14cc1c14f40a7e1b55330705720f7d275d01b161ee00f649a4b8d7e2143c27181d7406c581e8d34c61d6c4f7500c010caa055942fb00ce0055017ae099d0200430120c013ad885be02fb019543d6006880f5b04ce8314273f034ca1ac8357d05420404a1c610e3486b5035c81b2c0d7002c002b9075d01b161ec90f65a15d40eca9e4607e10e840dbf03b08e8209828e8706bf10a7a73fa0c52916d0dff86e950b3c858d19f905830faf1eba06b081e6938861f92386c03c84277870fc3f2410702a54195127068d7d432a81734662c0ce10ce68655032c81a5406a00ccc0b5f0d624277826090f268350432c819cc692413b03d3a96d503f22704cf40c7a5d0aec1e990f4087e682a107774404c1d383d0682a002a1020250e30871a435a81ae40d9606b80f44a0ae0381c1f7e0aec1af20e07076640f2e9d450ecb057603efa100905a09b4b4da526cb8347606b9035e81b200de806f8037d074e50aee053d029f813b8396e1a264f2f016ed1b6885d402ea815300afa8416423c010b4383c059f42c6816380ace08b608b304024168218a50b8a05c402e30171c0abe8552020b211243660842242c681638116c046a422ca69391a3c85960e64a16790c3632460540693e3aa4864c029e00a800a840809432980ca00e308719438d21c6d0d6a06b7035c81af00d8606cb037980e100dcc06b8038301b4c3bb882b80f14a7194ec0478950e861dc40e07074c82760121d3c26877303c201e2038ca07774dda81dbd3b4a045c422da142c3b468ce642422126097dc780108681e0d0f05a719436281f7638ca1b140fb71c650d8a06aa00f6a0764428586ec137ee1d5a0e85877dc3d547774381c1b7e03db81d950a181df84e1d8ccc82861de18ef7a25a10cca8d87432a80ce00d4e1d84099b02d04eb100901362486234312211b006708614032a814190d5804cb0cfa9c288e0703a100f6e10b00f2f1c0e0fcd06284ee2a18100c0a062c03ad01e200fa803104353a19540cca1c65028581f7536281d9902bb03a100ed8879c44b4013a8eb141d38ee14719436281d2a0c509dab42f2817980c5a078403e7817f90d3c8350432a819640ca806650331019cc38ca07db4d8a076640ed4850c02761b80827601ee43b4c9c650d2e9d8083bd9da281100142c21601d7e3b3a9b140e1e06aa03b261d923b30847c0e32876490aec6e163b261c6503b2215d8381c1d960a1875e20eee07644af187aa8d8f07e4832a219610cb69394432a819640cb8069e035701a64da0418910c4682e002e785af820120b410bfa054702a4016cc0b6a1bb60f851bf707540756836426e020ca88658432da4e0d0caa0659032e01a789c746d3418041bb00700087542cf2121d0c529b13446321928754c1a9d0d5486ab432a819680cb80654033a1b5181982199121400655032e01aac0c48909b1ff31c6503bd81d38395807c60e86a141c0a7e07d742bb0193c0fd607b93a891cdf109f1d360e9fa6c5104401b2e0ecb148f435c81ae00de81d390dc5076582012700539626e96080484ec0e8b8523d22da06b9035c0424137ee10b00d148742c3a401d254df22746d084669163a209bff0dd2a1634380a167a04009c2c0130013083456133637c89bd802d7a1308e88410d036288f130d970744137241a0e370d07ab428687a3828707aa8285813b0e7dc1a550d2e8655032c80cc0067006673701069e41a8219540cb2069503398d5583d5271543eb46994d5341f5d0aec1cf64d8a26cb83efc12190c509cd44144014480a26051403dd8193c36e284e20e6ba737c1a7605ff42f601edd36de8a2e0e70268a5086a6d9e386270420d3c8350432a819640ca806950339868a46aac1d8935f69cb70f6f064f0e66a33313876076a4d7da72dc3f2472e439941b700f3110b00ecd02d042cf215f10af686fe437fa11e808f205d502ae81ad40d6e0ce402dda1bd40dec249e35f687df4d9706d2d0d7206c8036681bd0dc2416380ace0449048f86d402afc18a10c080605031601f500fba85760e46071ed086804ec0e3a213bc0f26850b03d7a193c062086a74354219540cae065401a0068a40ed89c7603668208c090a87a742311b828283813b00c9e03104353a1aa90d568655032d019700ca80665033a019903700076c428707af8276071d109de0d624e2f8793835c86d2c3f34193c0620850b0353a1aa90d568655032d019700ca80665033a0199037001b0f0ed906284e1e218100e78075a38a305753697020043278142c062086a74355219540cb40654033a0d4282ba82469369684492fb9050b02760193c0c4886a74355219540cb40654033a01a301b16020042b91c4182ba86cb8dbcc52d4372c104a0aea044c38031a470fcd07eb383f069e41a8219540cb20654378b1c330498214d06b0412f8119a6e56099004c702d7a6f9c164a1a560ce88fd6432d018286d8418a106708673432a819640d2a035007900428c2d7c142ce0b4121d0dfc8702435a81ae80d9e06c60dd304938399813b00f72701a0a841c0e1013050e0f5104cd46af8a528243a1c610e368cc4435a81af00d8606d337391bf937f506294dbc818d10b2a1e6608b88cc6374b06fe438121ad40d7406c637c5057235fd074e0de78d8b8dfa0196d139835360ca8865b432a819700d3c06a7034c8188d0c488f2002de89a88277035543ca40801097c04bf108302004ddc9bdc822da11710892044b020124ba4243c10490ca8865644e61ac3823781324099a8338433a219540cb40665033189c2832a219610cb68655032c819700d3c06ae034c815c8d9f419940cc4067337010539069321ab10d5c8655032c80cc00670065836251b99031226ebc311c178c2af4100905a085fd038ca47d0d79432ec3cb408010c2e061607fca3c440caa0968019800ce05364112c22cc121d0b3e8a41437f21c090d6a06ba036781b1808b6845c4114098b810022961083440ae0ae451fa040084da420c84d98353a1aad1d908655032e012b40ca8066421bf148f435c81b3436ea6e16365c0fc236fc6c5a0a84053d36c50519025e84fa84b41b128d971b1481500202519cc8484497b07188dba243681d9a9b4e25df050e0f570ecd484724be448fc1e5109dc4b06090e8d8903c5a113035f008a5424704be4500410dc0cb68d67432e013206a64100909088485448d2112c089204164235a08603398855f435a8159c86a410090908891a423b0cbc83321b12822da10b820b416382cfc1a540d584c1e0e346d06366c9b2e0404a1c610e3486b5035c81bcc0e0c6ca210126c6a0c509b3d17d11307270703004301217d46a7c121d0da403800d1f859f82b9868ec36349b2e035c81bd0d944167d10d015aa0d708aa6435c81b480e341a4910eb040241682158d0ac4854b02a6069182ddc19951dae86551d9d1a4042b981ae10d7206d201c001c6835ac21d60aec1a5633e71a2d08051a57118d1a290266a6c3826740880d7dc08010480848242148106820941009090e845c422da08a0085a0493424c0483836d869550a4469620c9e1ae835c119cb344919cb33cf06b9035c1aa88201214880a46088b445b01ae4d76410090e348e84435c810f8087628d20d70045a422e210b0d1646b8c0c048a6741a821708542c16f80b7e09e80ab9146c4d6e217300b9a22aa0600935c01a82156d0cb202e812411a490b3d062842e6817d40b9604cd419c219d10caa065a035601aa80c5c86360c4506024180269e00bde06431caf0655032b80ce00cde04ca099b0486431426aa90918073c0d5a0180906009a7802f79366834f20d410caa0659034901a540ce605af4266a1734d2e46a3c0fda6a9e1d5a100a3548869e4d39092c8180217d8040085af434aa1a590d2e8699432a8195c0cb2065c019c01a4c0d1e065b0266a13390ac804be0d3404128100212190916075a0203869fd0d2a869646a5819540cae0338034f019bc099a9a78099505af4d3c21a790caa068e034901590c5d418a10c04830042f7817340bea34e20400869e41a8219540cb20654033981335099c84c91a8102004214010ac2b6417b8097e23320d3c8350432a819640d2a0673339105760f850200424321110088c15ba0894137e1d5618a625f2339a090e86d2036f0124d0a5c045309d318f7101303700372013cc27e41e3d09da1e5e090e9a300c5319cb34070553082d04164520a11240b1c091f08b91a3d0805059e42c70c45821e010fc20b4121d0c528704438321ad40d7206fe036901c6810ea859e42c7016341110124e0876043e082d0412426485af8100210d4086e104a0ecc85820fd119e70d09a0ae0118c86b9035c01b34090a84844d0b0121d25e8054346e18ed88243a129833ec124e0e9c1a104d0187e683bd013b0d04418a10c48862348ae218280c2c29760f7219fe0cc181f142d0c8575046324ccd19cc891f297b19f4046323c4c0d7206cd0242a1211293492f60d9f05bc0b7705750fbf048742bb0523d19cc9333435c81ae00d9a0e71497a01b0d1b86231e0aec08c6435c81ae00d9406cd037781bc80de8048542422517c33ac0402416821059043065e6080484130108036d00abe8556423a011dc29348f3b1b431606090f048742470193cce0c080121660d8b02d7a1335099c84c9216304874cc4214600932051f02910126c090a86cb4366a1ad40d720718036280e00335899af42bb164683ff81f8d0ae8117233548e98308718434b2320ae0330604ec0100212193338198e4205810300918073c0a1b072f8100215140b5c07b203e681f480f8e83e043c6a0f411c9812fa4142017bc972c5b680aea07ed03bc01d3827ce1f5a2e0498550cb98610d330207e8416007d78cba059340a8684874cba81215093019760fbf056242afa17182a6c15cc48d459c50ae61f7e0ffe184d0c7b8650508ec195b02a1a14980fd499604233812150d9886b7036a018a532ac982d032406348314a61d831d6863442c798ee8376261d10d720467036684858ca5a14bc30ec84670242a1b2d0d9a86b5035c80d800d8a63e20c5287ff031a263ad08ce0485436621adc0da8182d0fd50629424221b2d0d9886cd435a81adc0d7206b4035f01ba40dee06f9038901b500e1e071d037600e000a8685260c21a59c5057019230c92018d131d6858f323318660c530629430a019200c68863502c7816750b2605780c8c2119c69ac1009082c862843dc81fac0fda19004234064200c24063d42f6013b0320286024862869e816820b600c3a852b03cc213a80bf416840c5102d0424f263e505b0061d428101158219c63c81684111cbe4c1c61291c86b5023b01b2c242416ed0c3805d70b9685328201211d80af45f1e080486294c5c012110d9686cc4366a1ad40d6e06b9035a01b640db806df037481c300e3006e3038e81b14082c863443ff81fa90804858f0c6706151085c1162080484874168217f40930044a0269061510aa8042e0219016ed0bf604e80299254a109e4860f031ea172427fc17d80a9e15ae080484874314a1ffc08ec0477020b252380d6886b8431a21ad40d720635036581bf80e1c071c0242a11a0093407ae42cea21d50b2602b802bb189a8314218100c0a188a0fd607b903f681f140ef404ec0c4181848219685ec030124e500d3c8350432a8196430f88673028581f5d0e9c0733085987a482de018a130f88655034f00c010bec4d9a0c5086950356016bd0c5c85f52d55062943241871820121ba910781bb20c529865024221b2d0d9a86b5035c81bdc0df206ec02a1a1928ad041009090e8476020b21ad10d6c86b5035b81b0c0d9606ea0361012150a868498029797c98c211843820121ad00dee06f9020b215dc08ec15f60e0887064383a1ad40d7206bc036581b480d7652c60ffe52720ffe1faa080486294beda60b1082604670242a1b2d0d9886cd435a81adc0d720360038c01b500d8a06ec02a1a5f3c0c68858f1a6b06294bc18601d0c5e176c430c857ec2c8685434234014bc0c9404854365a1b310d9a86ce435a81adc0d7206bc036c81b7c0e3006d7036d01b8c0e16070f01c0052ed0e2e04d30b82216382d8809232d0317e142c785e590c5297ab4b1585f210c7405750bf101009090e97e4020b25f590930044a0242a1b2d0d9886cd435a81adc0d7206d9036f81bf00e3006d7037181c3c0dd80380026901664b40c1ad12bfe1ada08ee1eae0c5286344b8f21c692f8886b91069164d0baea150d08ce1671090b0402423a811d8085a17c40bdba163cb8f4121d0c52862f0297852ed0938045408b1086e05a1041642cea218835a418a508d004854365a1b310d6a06b7036f81c600dc604f3031a2183827ec11610d8686c6435a81ae80df807021a69057602ba87d681002130804c0210608048629424221b2d0d9a86b5035c81ad00dee06f9037e01c6007000416431a2163c0b3a859942bb818680aa815f605a085bb4b8a21c110e0a87064383a163c0d6a06b7035c81af00d9606fe037e81b480d7604854b0e0484816820b602ed8171443068163c2ef6162b0c4b172a042f818f51a66071c438ea1c790d6a06b7035c81b3c0e2406cc0af185cb0242c121d0c52862f0b18a19200c8e0543437621bb90d7206bc036681c0c090a849a0b3b04024243a0b410c5293010b26836bc0a8684164b388121509088468024d010b408ea0476043aa167d0d7206fe437fa1b600e0c0388038a01ad40d6e06d9036e01ba40db41739416c051a10c90187a05a0862942dda21c9098c0dc4431d009c00c5e04d20b3aa1758b34c1148219c12112934187a08048715438ba1ad40d7806b4038901b38082c8484423b011d430f40b410c5286344b8a21c610e3482d8035a81ae40e1c371208048629431a21c610e32871a435a81adc0d7206cb038981ae0106814684242251a430f413f51a4013ce2d4a04854365a1b310d9a86b5035b81ae40e3006d4038e81bb00a86850b03bd05b9c0c5287ff0b74818d12dd882c80fc707ff024f2112c3f1c1ffc0a5a1eba2ce282b80276008012dba854502a301ec80f9a07d22d7b16db42ba87e68b6ca15d43dbc5b510eac145c03eda15cc3f2418a52d9a858f031a218f827d085a22d2d049e4a5da5b1d0acc063d4303941983a605170291e1f5a090e82d042fe8163c093816b146d284dd83e1a15cc0b1c03e0424f252ed0ab08566031a8432d26b88607264904874314a163c09380634426fa14bc269c18a10d2a06ac0359827042d7c121d0ffe04670234012680fd4877a03f581fb40f8a16850b4881ee42d2804ec03a70580ca36c13b00f48860b28330538014201e7c0e8a079e4a2e020d10f4486b9043aa15cc3d1c51703eb40ae097cc0c012c120a8e0d3d04874314a1675093a049a02c78150d2c280613431a213140a5a3622080484750217813a0299418a50d9686cd442721ad40d72064a038c0eaa82012121d05a086294242a121108ce0468024d010590b3e8875423a81bf90d7206b5036500e200e2c1468436781b700dd206264b1aa174c2c36062f0a650487437621bb90d7206bc036681c0c9814121d0932049d1b4704874b1ba1ae42976849a0242a1b310d9c86b7035e01c3c0e2e470607100716238302d04b18a189505b0184e090e94684a5381ae4090a849a29770487438aa1c590e2e86b5035c81af00d6806cf037e00e000d9c0485424221268293434d208048485424225268295c960b021684e88243a1b310d9a86b7035c81b68070004df424e059d8201210bc23dc0c010c888d220d3d06b4036783990249c185028fa149603f615e6835a81adc0dfc06fd1a6904024243a1ba90dd686ec435a81adc0d7206b4036781c3c0d9a07160242a12110c4a94af020b211c8092684680c271583429e05648af0c12152b6a1212090e86294a500574d0b14058b0aa481eb527de861703f7a11dc090894610af90402416821ffc2b8e84b9025d80f0110128719435b80ee10dcc140e2b3c15b44404a1c610e34871b435a81ae40d7806cb035c01b4c090a84844a4d056d427de86170f59159f090f07ff03d724fbd0c50862943ff8185c0c2a03f84317211dc0c6a04844365a1ad40dee06f9038c018d10c8a05770af9149b106913ef42e5817380c2e135c0aca216200b0a07d8439a938483ff81ce0aa8c0b410c5287ff030301ff107b0958942c2854a43f9c4fbd0c2e07f3423b8121119ac141205a0862943ff855710c0c0632039e81ff12abc13ef42432121d0b9605cf018021a790caa0665033d0185c07b087f3423b812110d9686b5036781b940a0885260296014ac0926879d424a01399089e12360b10145c0fbd15454aa481ffc2a9a073803ff84fbd0b9605ce030b84d7007f0858603ed24f602adc16200b0a145c0a9487d883ff81fd10b0a15290fdf04874314a1ffc2a64858902c501df80fe8859d41c021ae40d9a048443d6a11dc104607ef43d2a0a10a35c100905a09526425c812ec07709528423b81df10a1651ae09088cd60a0b04874314218a50ffe05fd0a7101eb92a0004844365a1b350d6a06b9036781b580dbe06e5038601c600dd813ef42e50185c0c2a03f84317218d40c68852d02822150d09e4851f0249a166010b88cdd02fe0f198243a1ffc08e6047701fc2185c28d6828403d32208d0d7206d2037601c68092686284314a1ffc0b5e946c434aa0a100caa07a6434f0147c06008543431f814b4a4bc4fbd0b94145c03142185c0c2a062e431a8534529a894d54a47a15d8a5fc534c242412150d9a86b9291f04024314a1ea90fb08477024221b2d0d6a06e501bc01be40e30063442ca814b40afc850642190555897c822d80d7206b81ce30629437600e000e340543444b059d8100210e00ab8841c099d04854a4d04848234861382012121d0926847b423381b252584105a05a086cb436721ad40d780704038b9465832da4e0d0cb805cb1a9905740fc7047328ff04024243a11d8a40c218031741ab10d5c8655032c81a780d2e0e5806010576106d04024243a1c610e34871b435a81ae40d7806cb035c01b4c090a8484420b211d008ce124e0550156e0a0e050e0287851b10b960300434f20d410caa0659035601aa40c5086150312228083cf44c3c311c51783144185c0c2c4fa208ec105a05a08706038b016ed0c4c85c50c4b05750e9906f9435a86cb848f8e7189f4218a89a64121d0c529436428a814580a2e072b03de8150d0c9e06eb435b81b680a16144c42d11445831424fa10c54134c4a2304d549c0c16f4a0cc142c26a4943d42f6017bc0f70878c422604df830120d410cb206a90311a173826aa33220400848649f3a1110088c072c039c81ce80e7a04030327850610b44141d030121a7d06a08657032c81a240d1606a902858188d0b9c27960c50850b09a9218d8261e189228140602434f20d410caa0659034901aa40a16062849f42188d0c7e03200add05ec09f7a16f80bda05bd02f701cc90e5085750226011710d8686c4435a81adc0dea06f6098783a3c0aca0624439aa15a50a18058e0391a161448fc16bd0d2a8655034f00c010a160ece2185133b268907eb032784e59278093df4357219640cb0362e279a862849e62172c0bea062e431b13c581002153c0bec135c0180215610d3c8417032a84c650d1c1592279613831b17062849e2217b40b7a062e431f84d18188416bd0d32865c032d8d8b89ba84e80276405af434aa19540d14069e035181a9c0ab6830049b8215389cc418a12754135c01802156d0d3e835042e713628314217300b9605f502ada18b90d188636032d01aa818841ab10d5c8655032c81a280d3c0697098883008314218a8998c4e501b164e060ca88658432a819640d3c0d800c0506ae034c9307834521a2d26b88655032c81a540d580350260f0d8b0ab7065449b5065881002193c0c048cc84533a1a790caa0654034a8153c0b5e85491a3105ed02df016f40ab8932426b906284317243090c7e028403060310832a819640d3c06ae26ad05af434ba19640d5c430e0cae0659035201aa4062090a22635068a4345a19540cb206ac01a8034981804193c26a289cc1b1709b225930628499d84d110c54134902d7a43081d921a56268a85bd031224b0c353c26a06c5c18a10c5c8ece432a81a541ff205af4312224a4423c1ab10d5c8655032c81a780d4e069704c886028417a2364242418a1264e05af434b21a5d0cae0659035301ab80c304c6e0bda05bd05418310831421a290d188655032d01ab00d54062e431f831084b08310831b060c810020c010d3c8655032a01a48082484240adb055c469e855b8353a1aa50caa0659034a81ab006a003004314217e00bec062e442385af841e84858243a12600938048542cfa2230366c1294249c153897bc121d0930429625d43a3e0d6a06c31ce3048746732121109320e714314a1b19116c86ba031e091b869d0558835a01b3c40d41e3d0a3c1e8e0400864f030121a790d3e8350432a8195c0cb20654033b01a540cf2068b035484b210c488623417004b3d0a8a05460ab105af42e70185c199083a8039a8d8b8861030081002121909b684d94221826884e20d8b835b86b6820120b410c5288364686045b40d7206b801b801b900dde06f2037a01c180e140388038a01c5824b6929b426a04a810c5e11aa4291810500b6805b603bba150d0a5611d8494191ee8314a18d10a5e0543428f11cf82012121d05a08629493f24a480c68852f092085438168218a50c5e029003070150d0c4e852b09418167d0b1e12790439213cc0b8e13f20e0490da435d049e50d8c35be24c0920e03bc843681abc1f5a080484874168212e40974041402da016d80eee9269075b0150d0926852b0367a21888ec418a50bfa053b031e0167d0dfc86b5036e01c3068bc121d0c52863442978494c2a1c121d0c5292020917818d10a5e05434922849290dfe8702435b81ae80dd006c60292a126c22e4121d0b3e859e424e8165c8d841009090e82d04314a340c0a3e0493445b01b3d06d086b5035b81bec0dfc06dd02cfa16790c9205924766a12e40974139e08048629431a848380ef210da02cfa18f021a0863b02c78150d0d9e852b035a813cc0d7e06c3022e21135083a041e027f033980bbc11bd427581e8d0fda064f03e181ee40fd64556090e858d02cfa1bf90e0486b5035d01b3c0d8c045b422e2114c4c5c100905a0862948cba46a90a4604b8025d012ec235c84fc431d018ec1172137a0d6e04b9025d016d80dba070d1a2f04024243a0b410c528d0c08b6846f5238091cf4317846a90a4604b8025d010500b6805b603bba3ad80a86852b08c1018a50b3e859e42c6818ec0a9a06254689a15e030f4100905a08629431a214bc0a868522045b011711d7484dc025c816d022cc06130c4b076e03c7243686af4121d0c5291ae03b7043680b3e859e48d7818d10a5e059702a1a127422be124e0b1a1e3e232e852308d5246943bbc43681d74859f4361a21088684100905a085fd020a016d00b6c061202f18158d0a9a858d0490a167d10b01c7605a0862942fe818d122f4052f02a1a1488116c045b422e23ae91b4804520226016d00b6c077742a68178c0aac0ac20dfc86ff435a81adc0d9e06da0249a112826ec121d0c5286344297816540a86859e429101bf9116c06b5022da1b3c749c1c610e3686b5035e01b0c0dfc06d3105906294297819180c8e04e742cf2218836e41b3d0a4a86b50dcf115803122188d0c1624a20bb605d90b5f0f1a0fd1100007f3843280c509112432a819500cca066a034a81ab00d6610ac431721aa10d5286ab432b819640cb80669034a01a740d0c03500332017fd223e0733024321d9912d0112a017c2182c0b7e10d3029d21468091a85940322209e0777412190ffe0519029d214a404f0048d42c601190092e84d709ed020042432117808be0230039fa41c908fe85370801242a505c004bd05f10678034201a700d3c06a702ffa18910c46860b017c21464220810ff425e8feb81002121908860445025e84d88243218a10ecc90e6031721ab50d5c86af41ac2195c0cb2065a032e01a4c0d2e03480334016bd0ac8096802e7014e91d8684a30251056f831423b750c840697429d219640cce25a204008a58412023b2108ca34860dfc8702435a81ae80d9e06c61cef06fe0b3f04864299814a4857c121d0c52858f031e03ad8249c149076cc18a12184860b031221a9d0caa06ac02fc062e8314242e00c5c86ac4357219540cb206a7034b83960311c18a10bea063f02d7a4284311c362c0984133a04c0104a1b1832ee04f0048d423204f8831421a540d583d6204008486422f008c027c412681cd211720c2a18ba0508188e12481a560cc88972432e0172c0d56188e0c5083304331219910caa0659032e01a5406a006ab0791862387efa1f1484443b350d88891f435b8163808963a6620d006244353a1aa10d5286ab432a8195c0cb2065c0332819f0068003500332041dd09d8333220dc1072027601ccc205440fe04008486422f0117c23f414dc20d68feb20bf027804b4213dc81140801090c84ec08282117808be023003ab041740e8a850d0e8d0628430503f9c09ec8537023f20cc10cc88655032e01a540d5806ab1eb102004825233311fec835042128a858100240802044102a081fa25a10cce8d87432c81094086e34ae0400903a4212810a41a7e133a04009031432a80ce0104a843706c6010491afe132a040086540337010490994843718670fff0401020042e78273009920623420921aa9086e29fa0e54850d0e53020043050182c1fac08254212810dc202c89cc039984128100212190c5085af434b21a5d0d328657032c819700cde06ae032d813290c5c84124530014a00888044513350537023e84f687b086288353a1aa90caa065a032a019d07f6c18a10d2a06ac1e150200439c833310d3c8350432a819640ca806730209210dc412c0801090c845e011804f68314219fd06808655032b81a540d5806a81eb10200424323f35081e023003ab03f381e6a8f36431420ce10ce88655032d01a540d5806aa1eb10e921e6b020047dd210340e720628479aa13b009988338433a219540cb4067c034a81ab00d540278076e83a4831743ed909d804cc44650ccc8243218a11e6a8f9442d2813b0099883384339219cd0ce88655032b819640cb40665033e01ab00d3a068601a801aa812d002780311a39801d24048d4317214a40c7e053a42ffa146417c418a11f0c89684332a199d0cd08f16032a819640cb80e92035381a5c06b03d6204008486431423d980c4886a7435421aad0caa0657032e019500cca066a033e01ab006800664013c03a4809ee8e7b4317214cc0a3404650246a104908da0240421201650252418a10c14060b07aba09e10cf8867d433f219540cb2065a035381ab80d300edd0c5d0486431423d000c4686a74355a19540cb80665034a81ab00d66066402d7a18b90bea0f0942998146809e806444246a094023f43cf10c2a05af479c0695879d0628843106cf831721ab10caa0338027604cc831423c7009d804cc419c219cd0ce88655032c819680d2a06ac01a801aa80c4886234790018b90c7e061504c805ff8314218d806080e580bff07a9428683d082c207d78314a1c600e3e3aca0cce8659033e827886cb21658553418a10cce8668432c819700d2e0358049885af8100212190c4686a7435421aad0caa0657032e019500cca0695034d80d000cc804f7427b2182c08c8046502d7a1235082485f5023681749084c09020400848643142190806400615029d216bd0a34060b0246a39ed08ca0412423680901084812920c4886234305818542d7c163c31ec231c375418a10cca8668432a819700d3c06a701ac0267c18043ac43144100908b6845c42290cbc852c8300824321a9d14b0865502320d6b8314218b90d5886ad432a8195c0d0806830295053a82012116d1b480452082d052e02298150d1b70116e0c9618d20d3c06a70301218d8312410f40874105a0e340cde10eb049d0a870628419c219cd0ce88655032c819680d580350035500c010c0486244311a18fc4b0c1b5024f4121d0c52849d0292033f02cec114c249c18281cd88e790c49062842a7015610d14868b432a819640d5803500317217e018041c610e34871b435a81ae40d7806c3035c01b4c73bc189109f286a8432b834082012121d08b6845c42290114c6704100908b6845c42168107420b40a100c14051b09ef06c64663859f82c2816200b383956080484844242a11c840ec18a10508051a03122188d0a74860a0321062e82e585af8317221942d7c19300ca4053c029f00a800a84032802cd81668725c15386db41009090e862946ff838d51c7a0634438c21ad40d8606cb022da1171094a365e05a0862942f4017a80fca844902b4a280422e40b411c4e85b702dc017900e7407ce03f921f711bd885dd02270114c1bdc1e6e080484874168218a50c688b24038c21c690d6a06b9036181b1c0d9606f3038701ae008b6844e01140129408a604834235a3828082c84b8025d816d0061013f2080482d042a20151c0a90072c03e781e550f8487c8468b0cf38168218a50b7205ba018c01cf40fa607fd02d901fcd0fbc85dd06f2037b1089c045303cea17e809d433ee0804845b4361a1ad40d6806d6020b211c8255c17f41bac07e74224811710d8686c4435a81adc0dea06f60385817d00aca15a61b4886c3436221b150d6a06b7035c81b580db206da03668372108a60dc5095704d306d88120d08e60f620c2621ca090e88c6435c81b34090884a70253016790a868703435e06ee8376a1ae83634156113141a2e05a0855f42ea856386cc8402835506248243a1ad10d7086b5035c81b2c0dfc06d20242a35a82cfc17242f9c112022e4121511b221d6080485880242a12110b3c8210023da15e42afc1074083e1376083a120e090e8629435c22a990d720595036901c6810ea8cde09270d1004010200421c0d6c8277878b827984fb8332a199d0caa0659019c01a5c1a9c133a0d5c349a0cac86570cdf0654432c2196d0caa0659032e00ce00d3c06ae034c813391a4c05af42df86028243a34a909301172086c104a0cca12360934124e09dc04ef0f1502004209219590cae067b14c904ee0f3904ee0f350d5704010983067102d042c38167d0b3c8cf84178017882ddc195019a8104a099a82004264021640b5e8cc9082505ee0b5f05da1a59065c034c85af831421a550d2e8655032c81a780d5c084505f4086b842c81339097c104a0ce88d19048105be02e605af82fd07948693226cc345413350c5c89b306710447093d05990b3b0629435a21ae10d6a06b9038e01c6858e417702d7c19602094100905a084b8025d84fb83142193442bc24c1097c133a0caa1ace08da104a0c4a828009fb04874249a0da10d6e06c208a9065a0cc702a8082505fb09cf05d802ee80ac03e1420d90abe86b90de90437021a82be11398104a0dd486ed437721ad40d7406bc036781b180e0620b2090e848e02298116d0d8c88b6435d0ce882ca863482b90153819d80c020c5286274313218ec0c8e18d209d4045303caa15c80a9c05fa04c121a790caa068e0349085a837680a402a1c121511b220da08048487435a01b3c082c84470927058f0c6904874229814ac0926851f0a8704af0a7505880faf06cb435a86e58100218a10cf4069502d7a21580bce0a2f09cb062842f2817982ffc130c2674234030141ae83814163848fc0ce0266c10090e30871a435a81ae40d8606b8022e2112420b40801090c8628461ca12b00a6a05370257012b418800c9042068110c08880445039c8100c193e8ca542d1016f40bda2a420c508a5c432a81a9c0c48863614c50c92052e219540cda0338033c01a780d4e04da02ffa189114c0860a15df05a214c708630c6909684332a19990cce8668432a8195c0cb2065c019800ce00d14069e03538197c0d2e03580311a18910c0e0c7a42d1899b81002121d0c50862943ff82a810bca06360317218f80c2a0845430b016bd057007a943e3a15140a8c072d03a401ecc0f9207cb43e701f4c080a040a02ad008e007c0847f42c201188099c87c3425e013d41010850d0622018d10e30871b435a81af00dc406fe0369813fd0a7c051f02cf21658249c163405200875443604ff8100212d8096e072404b4217e810ce199a04008c334202008100b4c05a9164d062846050305418400c0542f30179c0b4605a702ffa2e150d3c8350432a819640cc4024042412118c5acc0801090c8444022281ce408060406057082c990bee092a13b102004243218a10bca0c054222011140806040605708277859340801080a040a02d2816a05884080112e80240424122f9108c60ae105c2a17dc139804124214810a8084e0a45430a82f9d17e08655033d02fb0272418a10d4e0624431b0ae58314219d80d5804cf42f7862e82ffa0d410cb224c20400862845cda2ef0179e0b1b050d018b916a48304058a2106008340b5e033b01a54099e8856026da17fd108619e6040084864504827d4137609a8050801235155204cf42370104909aa041b0546829800b5e85ff452c86958314229ac17608638026b025d50cec8655034101a9c0a3a84f40c490486431422c6c172886550332819d80cf40695035981235099e85af442b0149c093e025002f7813990c5c85cf0c890b7b45c702c6c1728865505aca17b45c2418a10d0806a7029d218910a5025860c50863805c2219540d4606a70312213d00b7a1832168e2be2090c8628433281ab016b2848d431721688093e26760400848645b2a27d4091a846d024f811b813100b6b432a8195016b2841242d10106c54fc18a10d4e09bf0311a18910c6e2a0e0c508b1b050d018b916a4830405aca19540d0809bf029d2149c534c12190cca067a034a8123510ac0527135306244353a1aa10d528655032b819640cca06b203430278c29d408010c508204020502cd50bca05e60315817fd0d3c8350432a819640d4a06620354809011464188e040085af44ba01a550d2c8240432a8195c0852046f021381a9c0cf606a6040e0a3383bd0b10832a8a30837121b8d0d6a06b7036781c600dd6085213d3063d0c690486435620d610caa065c0342019a0573c18a10c6e060a057704668100212190c508af9420681110088a07390244016bd12e8099d034aa1a5d09048655032c819740d4e06ae0312218b90c14119a0f8a02004314210490ca88951432a817940bcc069e0bff04c4099d0486432ea19790caa0657033281a14091a85270a75033003518120908c818320b4405a302d2016940b4c0a4e04b00254404808482456020801090c8406023782aa5092a0ac5031221a9d0d5086a9432a8195c0cb206ac035901a184acc0c100b7a0a76050d02a0c311c0801090c84124222011140910099d0559a182c131e846643562195432ec18a10c4886a74354a19540cb206ac01a8018b90bda2a820400840602368a69835a21ae10d6a06b9037f01c68424417e82ffc0801090c862844b00090109048463020d029a5093e046e0546a16f40bda0a6b0312226744dac26cc317429f106080a760311a2a0d0bf205ff41a8219640ce6133a0c50862e430c21ab50cae1a9a0cb40674099d02004312229c10d56841a032e0a658353a1aa50caa0659035600d404cdc18910b8686a8432b869a8518848282de817b850341219130012360ab888cf0c050664090505fa09c705fa13350a6004ec099a8314217e410ac88650c5d067a034a82158272c195434f41a9d0d568655032e019940cc8291a090c8628428901450271c0801090c840e022f0117c0916075603ad09c384b404828311a17490d4e86550d370402443aa1ae40d7004164224811710d8686c6435a81ae80e30070210e706b8082d06180c47046f0c31041a099d0338099d042809c705bd02f7016fc0c48878b4354213bc08980657022e20d000d8686c4427b81ad40d6e079f436c81b680a3c214e0a5005f902ffa1a790d448655032d019940d0e09680a750628433b219dd0caa065a034f01abc4a1418a10c6e051c03122133d0d4e86550ced060a0c5d08a60d89048742778113008b886c3436221ad40d6e06cf036a02790249c18a10cca8668432a819700d3c06a701ac017fd0c4885f9031b862e840485438346a19700cea133a0a9415620b1c127a090c8527029981235092c18e60bee09d84353a19540cf404c809c906284311a18910b9e06150272219e90cf68655032b826fd0d5a25860c508654432c219540cb206a704dfa1ab84b24195432a425d023fc25a0120418b90c2a19120d3c06a702ffa172c311c18a1136405ff42e5817d40c46862e4353a1954356418a10d3c8350432a819640d5806a9031721854311c127c272c18a10ca88658432a819640d3c06a70357017fd0c46863f0c5d052802fc899a84a206288272a19e90cf68655032b81a780d4e069602ffa18910b7a16be0c5085bd0182026203174112c249c196406a0260a0a5005f902ffa13950d3c86550cf505fa02b903008314219950cce8668432a819640cb8069e035381a5c06b0251a09ac133e12c085f7031420cc10cc48664432a819640cb806ac01a801aac4b2c1219095c04ad091b05ff4311a18910c2a06360c5d03304496219911280865c02de81aac312412190c508495024b014e90a50062e418208b78314219510cb0865b432a819640cb8069e035381ab80d32062442d7a16f4060805ff42fc862e831420cc10cc48664432a819640cb80695035600d400d5605af42ffa18910bf203040c5d0200432c019cc10b2104a0b5e86550d2b05ff446486a9830b85af81682158d0b8823220caa1a9e0c5285fd10c305f20c7b0673099b06c6445b21ae80b1a07020b3f040244832163810ea859f435c81bfd0e0486b8036681adc0d7406d403630127908ce0416421d01165085a1212080484874452a13b811f4843a021e810590d7088d8035c81b48249c121d11da084e02cf212110dfc8702435a81ae80d9e06c60249a129422cc1009090e88df0249a1b3d06d086b5035b81b0c0d9606c2022ca1211085a1152090e84a9025381165090886c5435c86cd8314a1ad10d7086b5035c81bf80e34088a10eb055b41a821964345c14d8267413390c048673432c835082b28568842104938243a18a50da406ec01c001c6810ea849342cf212a80b2e0543431e063482cfa216036d417b431cc121d0c5286c3436321ad40d7406cf038c01c080926863442cb859e82ada13350d1a865c0ceb06b70ded04874314a22340b3e859e42c682254092686cf4369a1ad40d7806ea038d8150d0c9418d2090e862942cb812a80c688543438c21ad437542204243c1ae41c04221c243c16790b1a05970c6906c5036900e0008b484934254859e837f21c090e0686b5035d01af00d9e06c603770124d08b484a80a870380038d020242cfc0b410e0c071602dda18950ba8189e0d721b920c508845042b8602842c06f6832b819ec271c1a5d0cb21aba0e3086b50dfd063a0be906350c6902d042e201720313c11d0053012ae0ac815b6098e13360d6e1bfe0c9c18ba0c5085e602fb85af826984df8243a09600964124e0bf40c020d9686cd435a81ae40e3003800404859e8327017b4301419340bf20c020cae1a7e0d6a1b3e0b5e8412434ca197032dc12682cfc1ad40d7206b403668105908ec12120e340809105f0402435c01b34082c8475090906c5036900e0008b8845b4243a16790b3e84a9024e0493828581778267410090d7006cd02422121508ea0469082d052802fc84e68249a08a020b4121d0c5286d2036a81bb00e34080902a1a14b80a5e0493431a2112808d0058f093d08010c530200424320f400824848d432c21964333c0ca00ca418d2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2048 code 6666 8713 == neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 2048 code 6666 8713 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 65, 76, 79, 84, 90, 99, 113, 121, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h65, h76, h79, h84, h90, h99, h113, h121, h145, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed33.L3Data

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
theorem Packed33.L3Proof : Packed33.R3.H2 := by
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
  have result := Packed33.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33.L3Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L3Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b42 b45 b49 b56 b60 b72 b84 b96 b103 b106


namespace Packed33.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 98)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 48 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33.L4Data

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
theorem Packed33.L4Proof : Packed33.R2.H2 := by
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
  have result := Packed33.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33.L4Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L4Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 192)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 31 1 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed33.L5Data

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
theorem Packed33.L5Proof : Packed33.R1.H2 := by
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
  have result := Packed33.L5Data.last (CertH5.Sinz.extAssign p w) (Packed33.L5Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L5Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33.L6Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 64)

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
  (sz.lift (by decide) (m.pinC 31 0 (by decide)))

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

end Packed33.L6Data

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
theorem Packed33.L6Proof : Packed33.R0.H2 := by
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
  have result := Packed33.L6Data.last (CertH5.Sinz.extAssign p w) (Packed33.L6Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact Packed33.L6Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed33.R0.main (Packed33.R1.main (Packed33.R2.main (Packed33.R3.main (Packed33.R4.main (Packed33.R5.main Packed33.L0Proof Packed33.L1Proof) Packed33.L2Proof) Packed33.L3Proof) Packed33.L4Proof) Packed33.L5Proof) Packed33.L6Proof)
