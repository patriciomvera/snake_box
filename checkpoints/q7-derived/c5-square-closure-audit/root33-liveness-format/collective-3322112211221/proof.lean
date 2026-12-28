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

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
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

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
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

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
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

theorem main : H1 → H2 → Packed33Bank.R3.H1 := by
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

end Packed33Bank.R4


namespace Packed33Bank.R5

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

theorem main : H1 → H2 → Packed33Bank.R4.H1 := by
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

end Packed33Bank.R5

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224555201)) (.fork (leaf 141304358772929) (.fork (leaf 4292891) (leaf 4301323)))) (.fork (.fork (leaf 4276483) (.fork (leaf 698225385127853240133640929290) (leaf 638797008801739530532833755139))) (.fork (leaf 12080144436) (.fork (leaf 26) (leaf 2))))) (.fork (.fork (.fork (leaf 250) (leaf 124527476834463938610626700)) (.fork (leaf 139103322218653) (.fork (leaf 99516339658901) (leaf 95118293082253)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 140200686117039) (leaf 106115691307167))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4489723) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4489627)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 62126769446957) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 90673421238059478307602444) (leaf 62129722662957))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 87420906365063) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 91277957943850287122137102)) (.fork (leaf 69826572574767) (.fork (leaf 69823350956079) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 99516071190661) (leaf 100615582834823))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 123318403422882320981606536) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 130)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 66528037642281) (leaf 66524816023593)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 4227441) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 121506572230797) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 145080544100153216701431968)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 4489697)))) (.fork (.fork (leaf 4489617) (.fork (leaf 118207768879239) (leaf 4497955))) (.fork (leaf 121506572230805) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 876496006111077417330701516834)) (.fork (leaf 4407707) (.fork (leaf 4260209) (leaf 4268551)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 12644987756547) (leaf 103366625961301253300994070))) (.fork (leaf 47833655336967) (.fork (leaf 99135754527527676485861384) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 46734143692805) (leaf 4211031))) (.fork (leaf 4235779) (.fork (leaf 4260183) (leaf 4227413)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4243811) (leaf 4211043))) (.fork (leaf 40133315338245) (.fork (leaf 111225898279995991730552880) (leaf 70927023743041)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 68727060930661)) (.fork (leaf 70926889525313) (.fork (leaf 935920755438411884356153589818) (leaf 3959644179)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4424089) (leaf 62129856700463))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 15944059559941) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 25840603766799)) (.fork (leaf 35736342749201) (.fork (leaf 123708011454621) (leaf 123708011454623)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 128759233702949702855835786) (leaf 62129856897071))) (.fork (leaf 4358523) (.fork (leaf 4276579) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292987)) (.fork (leaf 4210947) (.fork (leaf 40133315338247) (leaf 25839664226311)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627280851043) (leaf 4440501))) (.fork (leaf 4465183) (.fork (leaf 4456929) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 100949364581849158054887438) (leaf 99740291233316286277107722))) (.fork (leaf 59926403964965) (.fork (leaf 90068884532266470469812234) (leaf 43435608825863)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 140200686117023) (leaf 118208171548823))) (.fork (leaf 4243835) (.fork (leaf 4260167) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 152334099125939478508273848)) (.fork (leaf 134706081079523) (.fork (leaf 130307766132963) (leaf 226)))) (.fork (.fork (leaf 2072701) (.fork (leaf 4424161) (leaf 145079400388508748315492512))) (.fork (leaf 17248559265) (.fork (leaf 4260143) (leaf 4440525))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 51129237069837)) (.fork (leaf 33537051025421) (.fork (leaf 129361999467265690067828876) (leaf 4473269)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 152334099125940578825207992) (leaf 1193447346517305449837751713954))) (.fork (leaf 4473337) (.fork (leaf 4473315) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424081)) (.fork (leaf 4563499) (.fork (leaf 4555259) (leaf 105014032031887)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 4530727))) (.fork (leaf 4538849) (.fork (leaf 4522465) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 4424129) (leaf 122608365592731))) (.fork (leaf 140204578693311) (.fork (leaf 139034586759936223286427788) (leaf 123709890863261)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 124808194449539) (leaf 124807791796355))) (.fork (leaf 140204578889951) (.fork (leaf 4358441) (leaf 4342089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 139105067049149)) (.fork (leaf 13087637548) (.fork (leaf 112711552868493) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 4292977) (leaf 4276521))) (.fork (leaf 4276553) (.fork (leaf 83022322917507) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131177380490088539141456018)) (.fork (leaf 40134926082057) (.fork (leaf 62129453998121) (leaf 47834058006599)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 154147487882384119948886206) (leaf 131407277777123))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 122606218076311) (leaf 120295719893927177397289094)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4456847)) (.fork (leaf 4440475) (.fork (leaf 87421577519247) (leaf 84122371432581)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 106114751783057) (leaf 86321931657349))) (.fork (leaf 4440477) (.fork (leaf 153543024963568506460930236) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4292881) (leaf 4325753)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4309289) (leaf 113643749955258445145505848))) (.fork (leaf 66526426767385) (.fork (leaf 102762974726248130400518164) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 4276505)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 113643749955257345633878072) (leaf 68727597867093)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 4276601) (leaf 111225898279995991999184944))) (.fork (leaf 4358513) (.fork (leaf 4211067) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4227345) (leaf 148707174052606756505026732)) (.fork (leaf 130304812884133) (.fork (leaf 139105067180221) (leaf 130307497681061)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1974385) (leaf 128108608643271))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 112713432342661) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 129363770354696766184784012)) (.fork (leaf 125905692565637) (.fork (leaf 130307497500845) (leaf 134705544192197)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 4309321) (leaf 66526426865737))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 4325657) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 13745036271623) (.fork (leaf 130307497681093) (leaf 35736342732825))) (.fork (leaf 4227353) (.fork (leaf 68727597867109) (leaf 4358521)))) (.fork (.fork (leaf 4342041) (.fork (leaf 64328745918563) (leaf 40133852209157))) (.fork (leaf 40133852209159) (.fork (leaf 792320313167227029817276104736) (leaf 51129237069845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 68727732084845)) (.fork (leaf 69827109511271) (.fork (leaf 35736342749209) (leaf 59927477723179)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 4210991) (leaf 112710479126669))) (.fork (leaf 4407723) (.fork (leaf 4456849) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 46731190542357)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 4292929) (leaf 34636696870935)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 15944596496389) (leaf 47830836387863))) (.fork (leaf 17044242358287) (.fork (leaf 69826572574823) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 84628054252196339615170568)) (.fork (leaf 942099) (.fork (leaf 67627817787491) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56628003282983) (leaf 4362592317))) (.fork (leaf 35738356146207) (.fork (leaf 68727732084797) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 81000834017446539126980612) (leaf 68727732019293))) (.fork (leaf 4424189) (.fork (leaf 4506061) (leaf 4522397)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 105181121531399715726917660) (leaf 68727597867061))) (.fork (leaf 4210987) (.fork (leaf 4325755) (leaf 4309291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4309361)) (.fork (leaf 106115557138605) (.fork (leaf 12080078900) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 4243765) (.fork (leaf 11543207980) (leaf 59930162520101))) (.fork (leaf 21441483431939) (.fork (leaf 4227369) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 47830433718279)) (.fork (leaf 64327135043605) (.fork (leaf 4260215) (leaf 4407755)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4440451) (leaf 112709673787525))) (.fork (leaf 4211047) (.fork (leaf 108203214782563847118569510) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 876563)) (.fork (leaf 14844950634499) (.fork (leaf 14844816416771) (leaf 2348965891)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 67624193450011) (leaf 15033171979))) (.fork (leaf 123709085524113) (.fork (leaf 13422362635) (leaf 97))))) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 107598678076773038304034852) (leaf 738254851))) (.fork (leaf 23641312026627) (.fork (leaf 14844413698051) (leaf 4243837)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 6778806339) (leaf 7718346851))) (.fork (leaf 7181475939) (.fork (leaf 6913040483) (leaf 102762974726248130400632900)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 43433863667727)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723173) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 4227393) (leaf 4227389))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 4243749) (leaf 4260121))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 35738221977629)) (.fork (leaf 876611) (.fork (leaf 54431396159491) (leaf 876555)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 4555261) (leaf 4538781))) (.fork (leaf 4424093) (.fork (leaf 1302559) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 1941613)) (.fork (leaf 2089087) (.fork (leaf 1548349) (leaf 1220629)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68723839311901) (leaf 4456897))) (.fork (leaf 4424117) (.fork (leaf 1990691) (leaf 1925155))))) (.fork (.fork (.fork (leaf 876579) (leaf 15033172003)) (.fork (leaf 1794083) (.fork (leaf 1531939) (leaf 1204259)))) (.fork (.fork (leaf 1138723) (.fork (leaf 286731) (leaf 54428711542787))) (.fork (leaf 54428443107331) (.fork (leaf 54428308889603) (leaf 2348900355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 4211063) (leaf 8523833451)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348867587) (leaf 4496449539))) (.fork (leaf 37934560485379) (.fork (leaf 68727732019261) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4243757)) (.fork (leaf 39034206347267) (.fork (leaf 6913024067) (leaf 4496334851)))) (.fork (.fork (leaf 738238467) (.fork (leaf 7181492323) (leaf 67627146567723))) (.fork (leaf 6913024035) (.fork (leaf 2348851203) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 131781917195880447467618452)) (.fork (leaf 139101174472885) (.fork (leaf 123710025162911) (leaf 106115557138589)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 106115288719541) (leaf 64324987297813))) (.fork (leaf 1351717) (.fork (leaf 13690830915) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 84023517546408279781031942) (leaf 99135754527523827993837576))) (.fork (leaf 1990723) (.fork (leaf 1925187) (leaf 15033172035)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1531971) (leaf 1204291))) (.fork (leaf 1138755) (.fork (leaf 54430590853123) (leaf 14362001475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 1712209)) (.fork (leaf 69827109511255) (.fork (leaf 4260119) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4227365) (leaf 14844279480323))) (.fork (leaf 4362575905) (.fork (leaf 4362592289) (leaf 1318945))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55528088969221)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 100949364644899552838074382) (leaf 4407735)))) (.fork (.fork (leaf 4489615) (.fork (leaf 106115691372719) (leaf 96217938927759))) (.fork (leaf 100615985504407) (.fork (leaf 123317222723171364021371016) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 125907840311429)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 145080544100153216969867424) (leaf 143871470688569400049107100))) (.fork (leaf 4440557) (.fork (leaf 4440541) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 103915996995733) (leaf 2023543))) (.fork (leaf 13087653934) (.fork (leaf 1777753) (leaf 62126769446953)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 123709622395033) (leaf 4407719))) (.fork (leaf 4407711) (.fork (leaf 4211023) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 4456887)) (.fork (leaf 66528037642313) (.fork (leaf 14362894422) (leaf 123709622509721)))) (.fork (.fork (leaf 1171471) (.fork (leaf 70926621089857) (leaf 139105067245789))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 140204444672183) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 135802505322647)) (.fork (leaf 40134925950981) (.fork (leaf 40134925950983) (leaf 12953575613)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 64327135158341) (leaf 55528357437477))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 89464347826477860678582308) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 132386453901671256282251430)) (.fork (leaf 48934106603593) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 1957999) (leaf 123710025212121))) (.fork (leaf 135801968418967) (.fork (leaf 131781917177864399489368212) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 119691183188135269071143044) (leaf 139105067245805))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 105015642841239) (leaf 136904298930329)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4424181) (leaf 4424173))) (.fork (leaf 4424141) (.fork (leaf 4424137) (leaf 4424101))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 118209782161559)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 151729562424653919393988822) (leaf 4407799)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4473255) (leaf 4489631))) (.fork (leaf 4456871) (.fork (leaf 113643749955258445950943288) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4506057) (.fork (leaf 147497805479605312215908520) (leaf 4424185)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4555257) (leaf 4506089))) (.fork (leaf 4538777) (.fork (leaf 12953559217) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 1450033)) (.fork (leaf 140202833862871) (.fork (leaf 10671595675) (leaf 55531042054213)))) (.fork (.fork (leaf 1237015) (.fork (leaf 142057860602720521998090390) (leaf 140204310192311))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 4456919) (leaf 4424153))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 4473305)) (.fork (leaf 1646665) (.fork (leaf 137826103662177163849269384) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4473289) (leaf 22541666164743))) (.fork (leaf 22541666164741) (.fork (leaf 66526426865689) (leaf 144476007394360208863641758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 84628054252200188107210772)) (.fork (leaf 1908841) (.fork (leaf 129968307114532419996565670) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 136904298930391) (leaf 136904298930377))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 4473303) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 149311194236051052899713198)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 4407807) (leaf 4407791)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4407775) (leaf 4243715))) (.fork (leaf 4260127) (.fork (leaf 4210975) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 134702859460787)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 135802505322675) (leaf 1286173)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4260175) (leaf 8657575969))) (.fork (leaf 35737953443865) (.fork (leaf 48933972287513) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 136905775554777) (leaf 4522493))) (.fork (leaf 4407703) (.fork (leaf 122109329903209914249134212) (leaf 4424085)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456905))) (.fork (leaf 141303956119745) (.fork (leaf 13087473688) (leaf 15504007363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 13087334531)) (.fork (leaf 13087318147) (.fork (leaf 1990851) (leaf 1597555)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1597547) (leaf 15033983072))) (.fork (leaf 1597627) (.fork (leaf 1597499) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1597451)) (.fork (leaf 15235309731) (.fork (leaf 124808731320451) (leaf 124807926014083)))) (.fork (.fork (leaf 1597507) (.fork (leaf 4440547) (leaf 4407779))) (.fork (leaf 136905775308983) (.fork (leaf 14362632278) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124805644050563)) (.fork (leaf 128108474425509) (.fork (leaf 128108474425541) (leaf 4505989)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4522421) (leaf 125906229436549))) (.fork (leaf 99516339626117) (.fork (leaf 136905641205941) (leaf 1761367))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4555235) (leaf 86322065875085))) (.fork (leaf 13423108168) (.fork (leaf 131407143526567) (leaf 4473239)))) (.fork (.fork (leaf 4489727) (.fork (leaf 128108608643239) (leaf 134702322573477))) (.fork (leaf 4440571) (.fork (leaf 136617030286625992909299906) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 136904835915977)) (.fork (leaf 4473285) (.fork (leaf 4473221) (leaf 109961363914776)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 136905775440055) (leaf 79187223900077411688054791))) (.fork (leaf 43432789794823) (.fork (leaf 47834057990151) (leaf 4210951))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 1253401)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 140848787191137255437123730) (leaf 123710025212113)))) (.fork (.fork (leaf 4489725) (.fork (leaf 15369789603) (leaf 15504023779))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 4489695) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 15504007331)) (.fork (leaf 4407767) (.fork (leaf 4407763) (leaf 131407143526599)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 139035177109789777520525452) (leaf 11677425710))) (.fork (leaf 17043571204103) (.fork (leaf 62129454243913) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 61029808365639) (leaf 14362001467))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 14362001443) (leaf 10200834072)))) (.fork (.fork (leaf 483363) (.fork (leaf 286739) (leaf 56631493189671))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 117659421818926) (leaf 117659287601196))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 11677884462)) (.fork (leaf 14362239062) (.fork (leaf 1335411) (leaf 7718330435)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 4362543137) (leaf 942139))) (.fork (leaf 876603) (.fork (leaf 548923) (leaf 1335355))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201489432)) (.fork (leaf 10201096216) (.fork (leaf 10201423896) (leaf 10201030680)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14362001427) (leaf 10200743955))) (.fork (leaf 11677319179) (.fork (leaf 11543085067) (leaf 14362001419)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1335307)) (.fork (leaf 3959644171) (.fork (leaf 10200743947) (leaf 62129454243881)))) (.fork (.fork (leaf 1892455) (.fork (leaf 109962840309806) (leaf 109962706092076))) (.fork (leaf 117661166649416) (.fork (leaf 13422362643) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13422649416)) (.fork (leaf 13422714952) (.fork (leaf 69826975162455) (leaf 69825364418591)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 112160387203096) (leaf 136904835899593))) (.fork (leaf 112163608428616) (.fork (leaf 112161729380396) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13690830907)) (.fork (leaf 117661435084876) (.fork (leaf 13691150412) (leaf 13691084876)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 4292991) (leaf 1876069))) (.fork (leaf 39035280089091) (.fork (leaf 11677818926) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 1946378259)) (.fork (leaf 1089541) (.fork (leaf 4424157) (leaf 4473267)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 112162400469046) (leaf 100065759117336))) (.fork (leaf 95669054717996) (.fork (leaf 109963377180726) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 100067235512366)) (.fork (leaf 12214755382) (.fork (leaf 12214689846) (leaf 12214255651)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12214255627) (leaf 12214296630))) (.fork (leaf 10939834499) (.fork (leaf 12215148598) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4227337) (leaf 122713866717090412655427718))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 61027123585067) (leaf 24740152582149)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 7181459523) (leaf 61029808365607))) (.fork (leaf 4260135) (.fork (leaf 22541129293829) (leaf 22541129293831)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 94568200896536)) (.fork (leaf 11543085075) (.fork (leaf 11543085091) (leaf 90719709601923)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 108311895646339) (leaf 95117487743109))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 141302345474265) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 105014032031895)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 16308944950) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 16309125196) (leaf 87421443301511))) (.fork (leaf 16308879406) (.fork (leaf 16309092424) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 1990763)) (.fork (leaf 1990667) (.fork (leaf 16846315755) (leaf 16309313699)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 15772008494) (leaf 15772221512))) (.fork (leaf 15772336214) (.fork (leaf 1925131) (leaf 1925227))))) (.fork (.fork (.fork (leaf 15772442787) (.fork (leaf 15772442819) (leaf 15772254284))) (.fork (leaf 138004481728715) (.fork (leaf 138004616012003) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 66524816023605) (leaf 12080021539))) (.fork (leaf 54429248413699) (.fork (leaf 39033669476355) (leaf 141302345490649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 17248559295)) (.fork (leaf 2105473) (.fork (leaf 69827243728959) (leaf 141302345441489)))) (.fork (.fork (leaf 4227381) (.fork (leaf 68723839311925) (leaf 8523849851))) (.fork (leaf 11677319203) (.fork (leaf 96216999387271) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 112710479093893)) (.fork (leaf 69826572574799) (.fork (leaf 4260137) (leaf 121508719730843)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 103914386186389) (leaf 123709890961617))) (.fork (leaf 106115557073053) (.fork (leaf 119307280507017) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 96114251522628260181950494)) (.fork (leaf 4260159) (.fork (leaf 29139004497941) (leaf 4506027)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4456879) (leaf 4522491))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 91818415939715) (leaf 4407751))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 110016824868412175078228012) (leaf 131177380490087439629828242))) (.fork (leaf 4440573) (.fork (leaf 69823350956063) (leaf 35738221977645)))) (.fork (.fork (leaf 4243821) (.fork (leaf 1335331) (leaf 66528306044981))) (.fork (leaf 8246941245443) (.fork (leaf 29138736029701) (leaf 69827243728991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 4276531)) (.fork (leaf 4309347) (.fork (leaf 4325683) (leaf 4210995)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 28039358603267) (leaf 18143619751945))) (.fork (leaf 12080021515) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 4210983) (leaf 21441080778755)) (.fork (leaf 12080021523) (.fork (leaf 548883) (leaf 548875)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 4227421) (leaf 4227397))) (.fork (leaf 18144022454295) (.fork (leaf 93091568025198314593222676) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 3959676955)) (.fork (leaf 4292897) (.fork (leaf 46732801122309) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 52232238784527) (leaf 79791760533807327459983364))) (.fork (leaf 29139809902597) (.fork (leaf 43433863536647) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4227437) (leaf 22542605918217)) (.fork (leaf 29140078370853) (.fork (leaf 29139004465157) (leaf 55528894308389)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 11677319187) (leaf 13691543628))) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 65427854876743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 4243805)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 20341569134595) (leaf 4440509)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 11544059948) (leaf 68725718556701))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 29140078338053) (leaf 1564735))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4243725)) (.fork (leaf 4211007) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 4424125) (.fork (leaf 140204578889967) (leaf 137221566992417901034094726))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 151124878140404171691163828) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 151729562420147570182111414)) (.fork (leaf 135804653068487) (.fork (leaf 124806046703747) (leaf 17114833147)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 67627683438643) (leaf 112162266251316))) (.fork (leaf 140204578824415) (.fork (leaf 103914386186381) (leaf 1417261))))) (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 4473333) (leaf 4473287))) (.fork (leaf 4456927) (.fork (leaf 4440491) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 4440565) (leaf 4440453))) (.fork (leaf 4407731) (.fork (leaf 4522395) (leaf 142057860575698924233867414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 138005287166179)) (.fork (leaf 138005152948451) (.fork (leaf 113643749955258445950943320) (leaf 55530236715013)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 56629748359175) (leaf 37933755179011))) (.fork (leaf 11543601196) (.fork (leaf 90673421184014633310388236) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 1335403)) (.fork (leaf 67627146567755) (.fork (leaf 100949364644900102929465358) (leaf 41233498071043)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13691740236) (leaf 1532011))) (.fork (leaf 1531915) (.fork (leaf 138001260044443) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 102762974726248130400632852)) (.fork (leaf 4362592313) (.fork (leaf 142057860602721072089448598) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 56630687948871) (leaf 4211039))) (.fork (leaf 106115288719513) (.fork (leaf 2080595987) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 100067638165556) (leaf 106115288703129))) (.fork (leaf 1515577) (.fork (leaf 114912724066449) (leaf 123158993305676)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 109412615250051) (leaf 24740957921293))) (.fork (leaf 35737953542185) (.fork (leaf 123157382692916) (leaf 123159664394326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 123157516910646)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 14698315828) (leaf 14698594390)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15034179680) (leaf 1794211))) (.fork (leaf 138003676356763) (.fork (leaf 138003542139035) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 16309289056)) (.fork (leaf 16846315739) (.fork (leaf 138005018599603) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 15033720928) (leaf 138003407855771))) (.fork (leaf 15771992108) (.fork (leaf 15772074038) (leaf 15772418144)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 138004481728683)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 134804600693310393056346270) (leaf 4407743)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 109963242962996) (leaf 4362543153))) (.fork (leaf 12080537652) (.fork (leaf 111225898279995991999184976) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 1105927) (leaf 123156845821996))) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 4440517)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033171987) (leaf 15033327712))) (.fork (leaf 15033262176) (.fork (leaf 130306155323533) (leaf 942147)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 139105067180253)) (.fork (leaf 139103053652125) (.fork (leaf 942115) (leaf 139104933028069)))) (.fork (.fork (leaf 4456951) (.fork (leaf 120899075936032527735685256) (leaf 129363770408741611181998220))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 4473253) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4489663)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 135805190037703)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 4424109) (leaf 140204578889919))) (.fork (leaf 127008023044231) (.fork (leaf 136617030286623793684693124) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 140204444672231)) (.fork (leaf 9060786307) (.fork (leaf 137826103698205960868233352) (leaf 109411541508227)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4522451) (leaf 140204444672215))) (.fork (leaf 118210990497927) (.fork (leaf 139104664461493) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 135805189939383)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 114908697059469) (leaf 135802505322663)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 137826103698209809360273544) (leaf 66526426882121))) (.fork (leaf 11543666732) (.fork (leaf 7718330403) (leaf 11543273516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 1275158531)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 65426915254343) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 4325665) (leaf 4243741))) (.fork (leaf 469803011) (.fork (leaf 110510650499205) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 123708011454609)) (.fork (leaf 110511187370117) (.fork (leaf 110511187370119) (leaf 55531981545509)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 127008023060679) (leaf 103367511432038939215151126))) (.fork (leaf 127007083520135) (.fork (leaf 84628054144109948558278664) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 1275125763)) (.fork (leaf 4292939) (.fork (leaf 8255332411) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 12080799796) (leaf 69827243663423))) (.fork (leaf 12215017526) (.fork (leaf 11678146606) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 98416693764227) (leaf 85222285795459))) (.fork (leaf 85222151577731) (.fork (leaf 1204243) (leaf 1138747)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1794163) (leaf 1794107))) (.fork (leaf 1794067) (.fork (leaf 1794059) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1531963)) (.fork (leaf 1925235) (.fork (leaf 1532019) (leaf 1990771)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 61029271330887) (leaf 12953559225))) (.fork (leaf 4260191) (.fork (leaf 78624276406403) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 4276489) (leaf 8657575997)) (.fork (leaf 48933166964745) (.fork (leaf 1187857) (leaf 12953526449)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 2080595979) (leaf 1204235))) (.fork (leaf 1138699) (.fork (leaf 4227361) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 136902151184567)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 145080544100153216969933008))) (.fork (leaf 136902151184537) (.fork (leaf 14698086424) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 1925339) (leaf 1794243))) (.fork (leaf 1794195) (.fork (leaf 1794187) (leaf 1794155)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1138795) (leaf 4506059))) (.fork (leaf 46731190509573) (.fork (leaf 15772057652) (leaf 15771828248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 1925139)) (.fork (leaf 121509793800333) (.fork (leaf 118209782145159) (leaf 4473237)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 14698266670) (leaf 138003407790235))) (.fork (leaf 1275109379) (.fork (leaf 1433647) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1630279) (leaf 123318403314792081432674440)) (.fork (leaf 12550783022) (.fork (leaf 14362828886) (leaf 12550602776)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 12550660251) (leaf 12550643867))) (.fork (leaf 14698373275) (.fork (leaf 1531923) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 14362435670)) (.fork (leaf 14362501206) (.fork (leaf 16308699160) (leaf 10201686040)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13423304776) (leaf 13422911560))) (.fork (leaf 13422977096) (.fork (leaf 56630687883271) (leaf 4424073))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 61028197556295) (leaf 68727329300565))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 4325715) (leaf 4309251)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 140203773452463) (leaf 137826103698209809360273604))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 96218744414351) (leaf 108311090339971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 4227341)) (.fork (leaf 100615985488007) (.fork (leaf 4489643) (leaf 4456863)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 79724190736521) (leaf 81922811273347))) (.fork (leaf 118208171532423) (.fork (leaf 7718396003) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 483347) (leaf 483339)) (.fork (leaf 16308928564) (.fork (leaf 12080930868) (leaf 1990675)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1138707) (leaf 11543928876))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 128106595147973)) (.fork (leaf 4227429) (.fork (leaf 98966247473176) (leaf 12953575609)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 1482805) (leaf 13087703092))) (.fork (leaf 13087719478) (.fork (leaf 11678277678) (leaf 4276533))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 13087563907) (leaf 62127843434513))) (.fork (leaf 37934023614467) (.fork (leaf 11545744547843) (leaf 4309265)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 81000834017453136196747268) (leaf 4260169))) (.fork (leaf 35736342700049) (.fork (leaf 62126769446929) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 62127843385361)) (.fork (leaf 123156980039726) (.fork (leaf 108311358775427) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 16980599027) (leaf 16309346531))) (.fork (leaf 138005018599635) (.fork (leaf 106113677893785) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 4292911)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 1335443) (leaf 12550832180)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 1532067) (leaf 1532051))) (.fork (leaf 138001260109979) (.fork (leaf 1597587) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 16980599003)) (.fork (leaf 14698143899) (.fork (leaf 14698127515) (leaf 16846119099)))) (.fork (.fork (leaf 4456937) (.fork (leaf 103367511432038939215052822) (leaf 84022336846697872777953286))) (.fork (leaf 4210967) (.fork (leaf 48934106603545) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16846250171) (leaf 12953526433))) (.fork (leaf 4506083) (.fork (leaf 4260223) (leaf 123155503644696)))) (.fork (.fork (leaf 4489677) (.fork (leaf 66526426882073) (leaf 106113677861009))) (.fork (leaf 12953460897) (.fork (leaf 51132995624981) (leaf 47830836371463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 114910844559497)) (.fork (leaf 1990819) (.fork (leaf 1925283) (leaf 1335435)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 13691347020))) (.fork (leaf 12550627467) (.fork (leaf 85221748859011) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 15033524320)) (.fork (leaf 13691412556) (.fork (leaf 15033589856) (leaf 10403078283)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 10671579275) (leaf 10537361547))) (.fork (leaf 9329238147) (.fork (leaf 9329221763) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 1990803)) (.fork (leaf 1990795) (.fork (leaf 16846315707) (leaf 13087367299)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 119310502109321) (leaf 143871470702081848601378972))) (.fork (leaf 1925259) (.fork (leaf 1597579) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 61029271347279) (.fork (leaf 141304224768245) (leaf 1925267))) (.fork (leaf 65427317907479) (.fork (leaf 127008828350631) (leaf 34637770711055)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 54430859288579) (leaf 14698111123))) (.fork (leaf 13087432835) (.fork (leaf 14698111115) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4496580611) (leaf 1990843)) (.fork (leaf 125906229502117) (.fork (leaf 122) (leaf 154)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 4227349) (leaf 83418980840616371454885892))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 4227445) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4243733) (leaf 14227767363)) (.fork (leaf 14227767331) (.fork (leaf 116561655005256) (leaf 14227767307)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 59926403915789) (leaf 105181121531399715726983244))) (.fork (leaf 117661971955796) (.fork (leaf 14227955796) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 4243829)) (.fork (leaf 15772319828) (.fork (leaf 116560312827956) (leaf 14227767315)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 116559910174766) (leaf 116561923440716))) (.fork (leaf 106114751783085) (.fork (leaf 4489645) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 99135754491495030974873608) (leaf 138004750229731))) (.fork (leaf 14228283476) (.fork (leaf 14228611156) (leaf 14698578004)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14228217940) (leaf 12550627475))) (.fork (leaf 98) (.fork (leaf 192) (leaf 64)))))))))))) (leaf 1252872095844639916863203786938))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), extraU1⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c10e608290413220bc10d2880bee18a202f785e88230205e70bd106e880b7c184102ef8608823841a8102eb8d1880c0205cf0a510171c7004142202d6816fc36040b021a5101188290405b705c1051840b5e344202d3818883f0205471c01030880a8a052f00a1060087c840b821c010fa08290413220f21039080a5a059f02310165c70c41b4102c7815786c84057705d1042880f440b821c010fa08394414221dd1015d40b0e1c0219d1061882802057f00a10f90817043e820a4104c881c8405771a51015bc6e4418a204310159c20c4184102af82e8808dc07a202870155c7d0417a21dd1062840a9e1c020177801887f441fa20d8106108374402ed02a3818883b02053f1e0103e886f443401029b8250808041e8205c10e0087d0414820991045080304052f0c51046080a4e17a20dd10147c694405170581061040a1e0ba2085101e88170438021f410de08394414221dd104608694418a205810141c37441841027f870081744132206d106288674405a20a0104608300404f71c010790409de0b821c010de0809ce1ca20a1100614094e38c209d10129409be3c0201d10f688680204d70ed101c882b4204cf06d10131c084c1421025f8d6883b0407820ad102e080e4437821d91012dc230404af02d106284094e39a20e908127c334409a208d08125c780404021a110123c033c34010243806887d42047f1c6107a8811440ea202170da886d82016f08410e308040416a203510e08875441aa2055104a8402ce016600af005b808ee02a21e5102e087d0437820e5103288030a046f08c10119c17043781022f86c08308204571a510113c064c14a10223812882302043f1c5106284086e04220de0810bc718408a20c6100c74084e380208508107c01443f220f908105c1e440a221b910103c1104172203910ec84080e38020d9080fbc07dc0b2101ff82e08264203f70cc100fbc7304032101f38f4883a4203df1c0100f5c68443d4101e78570805bc03c71ae100f08077e1dc2014080e9c210403a601db8ef0804ec02821b41075083b8400821f81035086b840d220ae1048086a440d02029103888075e01220f8080e9c2104038f013f05488071c05221c9103408010402961b41044080c02038f01c70049825041f020a6107708190435c204c105708073e060201cb864881c42038f084100e180c0409820491032081a8411c20a21044881c441f0200910f884070e3c820f110388806fe1f0201bb81a0806de36821f8080a5c040434820041032086d0414c20f0100a5804ea03671c6101b086c44162101678188874441a22051102208059c058101af802981e04122201110f08406ae1c22054080d3c0404098200e103208138413c20a61067081c040282094100f08055a02a719e100a981c0403c202e100a0813840dc101a381608067e14221c0103084066e0882002100cbc684403271c0105084063e04221c1080c5c01bc0601018781f083044082101838080822043e021d410780804ec060209410cf087b840e0208110000405fe028200cb0008405ee3e02070080bbc208402c1017380b181c0202df0101047082b840c821ae10260808841dc20301000087b841281016b816087a8402cf1fe10fa083f820257010103f0804ac0001016385808000202bf08410e3086f8417c203e10ef080504022e0de080adc1a843cc1013f8080804fc0282094100f08054c060204c100708190409c209e1067081c0402af05e100004054e02021ee10cf0800040e020221032082782029f1b410ea04052e128201e100a3c7b840001014381a0822043a821f610180879041281013f853083b840dc206410d708138409820ae1017080c043ec21ce10380404ae04420ce103208138411c200e1009587d8202771d410780804de000601408099c71841ec207610db0804be16c203610430404ae3c8203008093c6d043ac10123859083582023f0e0102b08258402c1011b8041802ec0041011780658798202271cc1073080182021f0f210085c70041141010783308000c34c201038110803fe0c820a60807dc09840001003f8250800fc015d00f78050802cc007f05c1055080a84007d00f38e308318408c208608077c3604011500eb86c08018201cf1fa107d08170439820a4105e081e840187008300614038e374200df85d080e8200171e0100058380200ff1e010650801fa01b71a210ed08034a01af0da102d08110201a719a104d04033e03421ea08065c1a841d4100c7835086a82018700bf0150802ac010e0c20805fc09041f820aa1005dc1084184100ab8150802aa016f1e010700802dc34021ca1065080484013e1e210500402be0942020107a08170438021f41052082284018200ae805bc38040f82009b004f82802016700a1060087c840b821c010fa0829041e4207210057c020c18420421004383f0401571b2104604029e164203208051c74841a420300804fc148412420120804dc78841c420620804bc68841f810093851087e040c821b41011087504011f000304a04022e1c021c2106104021e0842082100104020e3f82058107e0401fe0f821a00803bc6f04178200c102e0873043e8203c10ee0837041e820076803dc1704338100778f00801dc340209c100e087b041d8100778f0081b0435820ac10160401ce39820cc08037c19040981006b84608019e340200c10fa083d0200c7074100a04017e0c821b410d2087e0400b7068105a083e0200af0f0100018013a00a70841002087e040d021b8107c04013e068208810ea08012e1a8205410023c250402821e41072080c02008706410d20400fe14820240801dc710418820440801bc210400821f8107c081e043702003385c081a02005f03810ec0400ae1b02058104c04009e03021e8105404008e06020e8103404007e35020a80800dc0a0439010017864081202002701010440802043e020f01000181c0436020b010180800043a020d010280824020007000300804003e3c020e0103008002e34020a0101008001e38020c008001c10041002) (ReplayFast.packedGroup 6 0x1d8906c481624131201890f4483a240956028b01c5c0e2c1b0204b301e5c1704079504b387288308409660c51025bc24c4082d04b384188116e08b6047281c1c1a243542064103508130404421a89005180e0a07170fd1050481704146204368145c3804356200310544814c4051605d08255c380409560c5104c8877440b821f410050828c407a20a01036881ac40e621d808255c3804051204ab02988174410a205c10e008028414620e510698828040d62006101c583f4209571c890e28812ac19121ab1025980a2e0b820a31072880a2c00c104b3870081744148206d10259830840f4207210e6087d041cc21f210ec081cc4140104b3870080404091205810d288018411120e6100448730407361f090051828041e1203010ef0868c4120207090d848190409c2022105848000c095f0e910000412ae094e0c2106c0816041fa20061016d82822094f0e01072881c840b821f41050487c84092d02cf8f0083804059e030906f8817c43a1208c1018186f041e4205c10e0082644114204a3862887144184102cf81678127e3c0200d78d0081284053605c1055080a8414821a508167c78041c020d09028480b3c01ae1c510153817041ca20c2106c080c6c1fa200310484804240a621e0907688730407220e0905c88126e0c120440818dc34c43802085102434035e38a200d6824bc28040d620fd0806bc380401ae0c21072881c840b821f4102e8826443e4206d1024586e4201af0e0106c08160401ae053102e8821440b821c01005081ec414620d310508828041fa204970d284035e01ae05c107388682414120a4107e88694404121c0906048110201af0e01005081ec414620a01006b80f0c34a2031b050881cc4380202310d088368408120440806bc3804092e0fd106988700410a21a11036881cc401ae0230824bc0b2c09270809011840b3e1c020c5104c88164414a21dd1020b8170439821c010fa0802840f620a310728806441a620a1101e881b4412620a01035881cc41fa2048f061081604059e1a508247c00243fe1048b850086cc4089d02a782e88121e126205308241c7804007e1a008157c3fc40fe21bf105f880fc406be02af014d81b440a6204830f008380433e20971023d800c4090e0c5104c88164414a205c10e60870041ca21df1069880a9a090f0dd105e88112c0786044f0dc84120e3c020e010d00837c40be203030168811fe18a2099105288170438020e5105088308410420472823dc780433e20131021f4023e34820041032086d0414c20f010047411de14a21c010508811ce34421a508237c78041c02046b815781b440a620b310f38810fc0e621b31023182f44104203b7019bc3144060603368233c0ccc1841046382238374408961b9102278117e0b021a51022dc284408af1c010229c68440881044f8610805c40f421cc106b84081e17a21a710103831420877039105c881102088f1e0106288111c3ba21e710fa0810ea0897099105288170438020e51050880a4a088f0c5104f881644398201f081e7c0f3c0a6104438f7883bc40de21af081dbc2f44350203b6821fc3804052e0a0080cfc3b04033e0020821dc0f440a6104378d108018208671a21017f410be132202568215c109c06d602fe8213c160401560423808783082083f0a310de0802ac0461041b82e082902082f09910ee8817043e8200a101e88101a08270e010207c2bc405e2006081afc78041c021cf10678813c4384208f1025880d7a081702bf015d8101e058605308201c03c43ee203ff86288089c004103fb8dc883dc4132205c103b840f7e3c0208c1006087d041e8203df01fbc2704340101378420804ec36820041034086dc41a8208e105708190435c202210770804da07e70b7101f7c1a8406e103eb832081a843ae21e61010d40f9e0082068081f1c17041ce103df846086f04178205c10e608174413220d710dc8831440ae203d7045840f6e02e21b9081ebc25c402e103d382e081742079f1e71022040f2e1ce2044081e3c19c400c100a785e886a0434e20c510538816443d620c110e608350404e208e10718871c40c8206a10638818c400220471005340f0e1b0205810d288290410e205c101c88028400e203bf816183f42051f07b10fd88170407220a4107d880a3a07770eb10f4080ede18a20da104c8817040f6103b3835081a42075f1bb1061040eae0c8208e081d3c2ec4038103a3800080784042203b081cfc76c435c20db081cdc0404098200e10320813840b620ce1000180004072f01e107484056e02b60e3081c9c0604336209b100d840dee3d620c1106a0823841c6206410350813040d22037b018040e3e01421f2102e087d041482099103908694418a2038b82c083ac4184103878d288089c18a10383800181c0206ff1fe10fa083f840881037b8ef08240206ef0e01035886ac414021fd100b040dce3642036b01b7c26440b820a310558872c206d71b91062880ac408621cb10518839840b821cc101a181e84056502b78250808040b821c0104c880d0c114202b681b3c32c409620c51014f8264406c705c1025040d7e058e08b081adc0d5c3e621b9104c8877440b821f41005080f4406a50357815f80aec06a702c3036840d3e1842034b8218802c2068f1d3107e840d0e148209910d2880cfe3e621b90819dc0cbc34a21f31079886e44066f0c2104c880cce0b820e508197c2904142205c10e008394414a20c21021886e4206570731011840c9e34021b31059882802064704a101008170438020a4104c88228434a2031f8dc880cc41841031b818d8170401420e510161830840da2085101e8870043e820a110ee88694406621b90818dc174414820991036886944372202c3019887c8418421f41039040a8e1c0200a10161828043a620fd10151834c2062f1e0107008230437820f2100608170438021f4102e8830041e8202c3014f80c4e0da205310187c24c406170a01009880c1e3c621a008091c23841c6206410350818c4002201228181c36040b0202ff8118828c41cc2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af06f4817a40b0f1a690cf480ec407c10077808082d440e0204710264827a403d200010f74825441dd203b1037486ba416220ae90069c0c443a2200d307e0415fe020202e903a882504028203a90e74833a409d204690ed4871040afe070102388132413520411000081f8411d203110e88803a400ee05c10fd483ea40b0719a10fb4401de1ce203c10520826441ed2076907e08314436d20b6901b4801dc1181057f8eb48069c07c1057b86b4815a40905057782bb81c04055e096900b482d820aef01010264879a400020e6905b0415ce020208610334869a40fc2000082b7c06c41401054f85348153c0a860f2905d4871a414421f8101d4831a40c821b410234813040682030102a086ca404d205a902b5c0e040acd054f82a78190411c20a2104f0815041f02026906d482ea438d203a90634811a43b521c4102b380c04092200e10350813841122086906708000c020203110f8882ca40e0204710264826a40822000100348122433521b9104c8829440b821c010728828441842018100104159e365205a9018887444344202d70069c29040b821fa907d48034a0a9f04c103d486ea43a52022101808000c019205630f20813ec1752054f01d44158e0202054101d082b843dc21ae100008157e3e5204c903804153e3b520d1102a787c043e521b410d7087e0415c20f8102a0836a4365205a90f54871040ab702d70fa882844335205578e008154e14a21b9082a7c04040e0204c904d48000403521ee10f548145c0741054b808082d441a8208e1071882b840c8206a10d708130404421e61075481aa43e520ee101808000c01920701023881324000209510f708704435520aa88291c04041a021cc902a38350411c20e310570819040d421ae1011081a443e52000302914151e346203e082a1c1e04036e0056829fc21040a771a410260814de0d0202a90180414ce10820b710d5081a0439520ca90254414be115200a88295c0b44118105278420804041a8208e1071880d0415c20641035086d0435c21a410260808840d221f810f9481a0400060b81079481ca406021cc90291c1c0412021f49028fc14040001051b839480c020a2f1b29059480c040a271cc903804005e1c0202f1000b829c20a1f00370da080ca40682050b8f8881c420a0f0e010f1081484140105038510819043a5104ff80f08000209f7009307c040f1e078e1e00827bc780409e70a310de08230401561b4901e3c0f1c0461045b855080a8434a104778cd0834a2040f0207023b8116a09df02d1029440c1e12520440822dc31440252045a81ebc78040da2053101eb80c1a07bf08c101ef86f04339205c101e04068e034600208275c6b841dc104e78ef08079a09c705c1024dc39c43d4103378420808841e0206410da08238400820d410093c6dc40d0104b38f008380409661e290714818a433a20c3100898049c086703090d14837c40be21d0901a4810cc08560ff105e882084066d042b820f8170413220c510418810aa08670433020f8170414520e7101148290413221c290d2883144084e1bb1024d410ce1fe20432826fc05040207010300004049e058600a10f84830043e4205c10e60870043e8205d1073880f0414820991061483c840e421b91062880a24024e07f101494049e3c02000f808087bc408e60aa1041883084091204310041810a411820829001487f2400920fc903e486f24179203c90ee4837240b921d49012486724139201c9045887b2439120441076481b243592000f05648049c0002022106708190409c20689053080384119202c90e64812ae1282046f866480c02024f01e10264804ec024e08c88157c040401921f4901808000401c204e1067040dce0c8202208089c78040f121b8905c480b0c344201130f84412ce3c0202cf07a48292407e20749025940b3e059e03730157811bc097f02a10da481fc416921a51025f82904142205c10e00821440da205310598812aa055f1e010700837c40be21d0901a4867c4055e04b30d90808ac06d503738f00838041542046f06f8817c4069219f1015780dcc096502cf8f00801243a92024905f883524059d046f8f0080b1c0da20531023782cc4055e04bf0d9080adc3402044902a48212407f60431023d80a9c0b820a310e588136e0f620e5106d08135e03020c20823dc694414221c010125411be08de04cb023d8129c07860c210e2880dda09a70a810d288118e00e60948823dc78041c0203bb01c780cec0646028f0500811ec1b421b310d00810240c9204630261c109c059708c10d288106c378104cb81db8132c1c921c31016581ec40b821a0904c88702404120c508265c3804094e04cf02e0802840f620a310de08052414020da10460802ac0d6207310f248060413020c210158802c208df046f02658129c099e05c1025582084098504cf8504826441fa20c5106c080aca09971e0107248130c0b820991062882f44084e1e31025f80adc06d604c7842486802097f04bf024f4130e1c02038b80508394409560a01061083fc40e6203028237c78041c02043f01c782804026207310d9880b7c051605c10250812ac34020ff10324811ba0517099101a186e4418a20eb10227410fe094e03c3061080ddc1ba204ab02e08282406860fd10358810fa09570e010050828c437820a01005580cae0d62032a81bbc31441322059105288170439821c010050877c41a62037707e840d7e3c021a4901af412fe3c0203db85248092407b60aa101508712434a20a4105088170438020c490428829440da203d70dc840f6e3c0208c1016386f04178206d102e087304089209710424826441cc20d71001580f6a09671e010f78812cc009204bf024f81e24371203890ec4836240b12098900c487a241d1204ab014580e2a097f1e010fc487424118202c70de0814c40b82099102b88314207171e010f788127c1f1207890dc4876240b12098900c483a24071604aa825dc31441322059102e0873041ca21df100b08308209671e010f7880b3c1f1207890dc482e240712) (ReplayFast.packedGroup 6 0x5c30db040abe10821c61045c87ce4095105bf87b0816fc36820a91002b4170e10821c61075c8170c0c821a41029f81a040d721ab9046486a84157206a10d7080ae43972086102e7c32e4015105c38e3081a2414c21d1900a0821840e8204b9046440f7e10821c61045c802e43e720f39039c823a43a520219032086d040d12013b03a0812a20b7f1b39059c83d840c8206a10da082384112205bf009d4148e10821c610f7880ce437c21d3905f0834e40a720939009c878e41c7206390d1c828e404721c39061c810e4107200390fec8148c1fb203df03ec8170c11321f19078c87ac41522041102d481b640b9e03a90d2c81d441fd21bd905cc819040d421b4105ec81304044203d901a0875040276094102a5832640b7f0e4102854152e020203010f2087b840e22000100f0827a20b9f05990288834440bde00bb076c8173c0a960f0902df4152e060204c102488152c0c8206a1052c877643fd2068901b88186410d20dd900f4813643d5208c904ec87d420b9f0c9902e7402ee3f8200ba82e7c040407c21a310ef08057c0b1e0a5903f4879841b620c69032081a8435c205d90dd4874a404420e3107508676409b21ea9038882aa43ea202690e74866a413b20e690000809841d220c2104448173a0bdf0e5104508170438020e7102ebc092c03b2044082e7c36040b0202df01e18173c01621ed902048175c0acf05c100a44170e0b8603a90ed483b641a2206d902b340c5e09ae1a5082b3c159c3f8204210d6c830841ca207a1045083ec40e4205c10e608700407221f4102e882b64040202d90f9080a7c3c020e01029881b4439120317002b8156c36821d6103b0817bc3ad200db00b480abc39b2030a82f9c04c4340100db85b0833640bd105ef8f00838040e021cc90264805bc0a82026902f7816a40bd60f09050082cc4062200db0d00417be365205ef003b40c5e1c020a5906348172e126205c78d98828020acf056702e38172c165205ef01808145c3e521ae1057080c5a0bdf010105a881304092200e1032081a8409c209e1018c8746406e20869067081c040992000107348146c09b20069046c8346401b1051b852c8146a04d71d110d9880b0404d606d082e5c172c0bd7030102488179e0d4208910f884178e1d8205df8135814c20bb7039107684175e0ba202290540818a4021206d102988174e12e21e3100054173e18621b310fac83d640eb205c10e608174436b2029f03684172e399203170080823841c620ae1032081a8435c202210f3087ca40e021f490000814040b1e03e082e3c04040a8208e105708190435c204c105ac808843e520ee10180873240e021f4900008140402820aa9052c87e620acf010105a883c24019205670380811c4099205c702a0823840c8207a9031880d643ab2022106ac8158c0ab200010788839a416220ae904ac80c4402b20fc10074828443802051100f54171e36521e410648816a40b7e0da90f2c8015c18d21b41072c819620b871a5902c5416fe3c020e01018880b5c01ee003f050880b0c1402029f0e00821440c220531016082cc40b771da10d004159e3e52055b0d708696414b20ae101d4831a40ace054081efc29a404b203de82dbc716418b105b3822c811a41b3203a882d7c0c043652054082d5c13ac15c105a7871883a840a821e4105544168e1a82015b06f04167e1262085881dfc360408521b9104c8829440b821c010050834c4077d05978610806040b2d059b8700839440e4205c10fa0801643e420a010161824c4036105978e28812ea0b271f9905544163e34620de082c5c015c0b0f075102a3c6d041731025f815b8127a07bf1da9062080f7c0752025f0320813040442000302a386d0406821f01003b83e640b0d007785488145c0a8105878f00816a40b0e057f83cc86e64093e02b70d004151e16a20b9901cc8151a04bf0b5107f480c640a8f1d9906cc40f7e0b32079102888161c15220b2901ef8000c04420ce103208138411c200e102a08350436520547018040f7e07be025f0d948150411c20341032086d040f52022104cc8158c03320698812fc097c0e0209e10f948190435c204c1057080c04062f054706a04097e02020b510e64811c40992030102608124401c20641035081384003208e103f487a6437d20e9906708350412a2000104f480ec406221ae9034c86a641532029901ad8097c3932031681efc04040abe055b03808732408e204c901808104402de00e1028d8150409c20c6901348338400021d1100b38122436d200d301b480f7a0ab709e10f9480b840c821ae102708130415c206e100254157e19321b2902a082b8402de1ae102af40b9e3e52070082c3c12cc0b51051b80808130401c2064102708278414c20ce10380825040992054f824c800020a470523044c802643e320f190f5882a440b52054f01d4834440a360a690e208161a0a371de902a58146c16a20a210fc0824640e320093032086d0435c204e10110804ec36320b1901734152e16a204c100708190409c20a61018c8746419c2094100a080b9e1a32057282a7c2ea40ea20fe9028c8190435c204c1048c8146e0f020f8106808146a0b0f058702a783ca414420119032081a8437521d290f0c86a843d5201e90fa882324335202890173838620a9f0d010d688153c38d20c6902a580c04092206a1030c821a40ab5054b82b38152c07421a190da0828640432055b8f548156a0acf026902b34153e1f0204fb05108190409821ba90e948706406021ea90f708332418321f5082c3c20640e520c6902c38340405d2030102608190414c2094102a5c73a406221d11016b86884148205c10fd483ea4073f19a1020c4161e0b0e0641026080c040a8e03e10ef082404073e0de082c3c04043fd2068903f482fa403d208c902c387ba20a47010102918152c0a9e08190394831a4060204c10248803840c8206a102708006411c21fe90344827841fd207e9053086fa417d2086901f4833840a8200030134829a40afe054305d4877a4075204690ed4801dc3ad2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df902bd409ce0a22050482bdc15ec0cff05110d82415ee1a22057a8321c14443a09057b8288809e4190a06730548815ec0209066f8f00838040cde0643033f80c24090a08850e84802143e0a06730f5882a441e0a070506888196c0bee03c103088170438020272832dc6f041e4205c10e008290411420083026b8046a0c871e0107008692419e204f10478812c4360a0b05068881b640c8608b0833fc19fc04f203050e82834140a0a0905033982a44020a0d11003380f0404ee0610833fc19fc3c021e05070281814340a06730f5882a4414e21af9068881b640cb603c10ff0817043e8204a107f08180e019e044102f1c07643401067f8f00819fc35b20a0501618028418021f2102e0870043e8203c1052083c840e4205e301358180c00920fc903fc4180e07be0603079c803dc0ce60a9107fc409ae154202a101024178e380a0c05033982a44100a0d110125827041d81067f8700819fc380a0c050202819cc15220805068881b640bc6024b0e008300404d60a00833fc78041c02067f079c800143f9206730f5882a443ff20ff9068881b640bde003f007b802ec140205e30d00804c4019e067b0119839c20bc71e3104e08178a0cff1e010700819fc00920fc903fc80f0415a205c101c881b6401420ed102e381b420cff0e01033f8280401420c010f908170438021f4101e0829041e42072101ef80a8438920d11005f40f7e0c0600bb076080b0400421f7101ef419fe36620267033f817040ba20662833fc6f041ca2067e8133c2a8405420d11036c8099c0481067f8301802ec0cf706d90368821441da21c0101c88284417220ad1001087a84088202c10dfc819de34e208c08339c1c0413c21f29032086b840a7e0ae106a0419be3c020e0107c481e2417120bf901fc877e41bf20d11036c817e41ce20b9102e080e4401420ed10335c280405861b3103684199e172205db03684198e0db206d0832fc2ec41f21065b8cfc8019e3c020ec10160817dc138206c100334192e3ee209f904604190e0ba20ed102e080e4437820ad102fbc3b0405821c9901efc07e4118106038f7c83be411810647837c828020c4f1a210d7c4143e02a21e5102e087d041ca206510287418ce04220af88291c148c0c66062680d9c02ec0c5f033301e04188e0b8200a08319c0be407c104af8000814040c1502038d088080c0c4106278e30804040c4e04af0ef0839040a0207410ebc818cc0c7606230da083c04077200010588818bc0f020a21038c8190409c21b39058c86d84036606688317c71840c5e1b610d9c8190406321d190323418be38c201b30e7c819a43a320641067c813e40c5e06028319c210438c200b90f9c8031c055e0979031981a22095f08410e3080404095e08b9005c87ce411f200c704bc80f7c36820f0102fb819040d1203190e8c8044402d2000107348191e0cd20b51037883462095f0841025787464057206410350869040d2206468257c210438c201010257805a40c760669032186d0401021d41078081de400020499032586d84137204e100dc8191e0c8e0680832bc7a840ca70c210199839c20c9f041b00504192e10821c6105dc8191c0d021a4105b8819040d420a2101b8821a411d21f51007c81e0409b10647835c818fa0c8708410e308040400821db9010c87de41cb20f61001b81a041af21b61035c82ee436a21f51026c815e4093200010110819040e12063f8154824020c771c610080839a414f200010db083c0436820f608257c04cc16c21b41073481ce41ef21d410305c7e640ef106278e3086de416f20eb9031382d841cd2060b02574189e10821d19015c819040d421a410d5081a040d7206268257c210438c201010430803cc09720637034081ae4119206890eb0819043682022101bc812ba0c6f01010d20801040c821b4102d883c04095d06338320817de3a5205f7039c823a20c5f1d7902fdc35e40af103df8edc80864035208e9039c813620a4708410e308148c01721f3901ef8031c3d72097902fd418ae02f208c08313c6ae4119105e78e6081d620c2f1e010700812843cf200a10d008280402621b99073c819e434f1050f805d800820c471c6107b08188c36c1060b8e30804040a020001011083c040c821b410344874641ec21b61075c8182a06171b410780416fe044200008291c21040a4605bf02e180c2c14f2050f030b8179c0275050f868081e040a860a210548819040a7e050e8063c09e41a02078101578031c0231061f8ef48696438f105e78da0801040d0206b90154824040e120691032081a8417b204c1071886a240bcd06178ef0839040a020741030b8188c3682061e8311c210438c20041063c8086408f20761009981a040cd20bb9043c823a41f721bb900544187e06520341044087c040bcf0711003b87c420c2f08410d2c8296435d206030320801e411c21fb90e8c81c441a820fb905488185c015205e703404185e38c20101030b800040f720f01035086d0406e20869030d8136437721f5105dc803620c2f0617006c86ee40c361b41019487c420c371db9010c8136400d106178e3082ee4036603b90da08184e3b720219026c87d420c071c610080817643a52022106ac813643ea2000106dc82c420bff08410e30804040bfe1a59052c816e40c0606410d208176437521d290d9c808840a7e0681026c86d840d721ab9075c823243ac203830da082a4401021ea9048087d440a0206078734800020c0708410e30823840e12068904f0874640b62070105488180c36c20eb903058181c119206b90cdc81a040e2205e782f382dc20c1f02010d004181e10821c61008086ae409721d510340803641d2206068305c210438c20101028081d0411921ab9025c81a0401b206078020839a436820f0100004180e10820101059c83d84137206a10da08138406e20619043483c04037204d90f5481a043ea206b90154839a40a3e090082ffc210438c205bf0185802e43e7203df0f5c817ee0bee064103448298400c602ae82fbc17643a5204d900d440c2e38c2) (ReplayFast.packedGroup 6 0x3df00a041cee3aa20624839bc68941a81073383c0806dc0275072f842082ea40f020f8104a082894338a022503a841cae19521c2506b041c9e19520f2881d9c0ecc120107238d20801040c821b410470822041a821d01018041c7e02020041004786d04093208810780804ec0a3e030082bfc15fc3c01025f82b4835a404be06bf8f00815a40d7d071b8f58830920e2f1eb1078241c4e3d6204248387c7ac41049070b8f58829c20e0f0e010012829a41fa107038fa0877420dff1e010fe283f143401066382918198a0df70911025441bde3c020e010250802840c8f06470d0041bce0c560441028783f043d4206ef8d3881bae378a08c08373c0284180205c10e00839c41e42062b022041b8e030205c4836fc2284017506db8dac873040f8906d78de283f020da704a1010083d040b821c010fa0839c4148208a1006081104017606938460869c4004105c38f0082f14154202a10120829041422065102e0870043e8204a10d08879443402044101e281882018f02a101204080e03b21dc50101811020cc70663038080e0c13c21f29032086b8409820ae10180819cc055f02af0cdc835020cc7089903318031c0a220ec507a282a4434b205c3034982d120d9f0dc50db4817120b870841034086904008201c5032086d0435c21fe90344822043d8a0301048887ac40b8506cb8610806040b8a1a510db48099e06d208c08063c031c04cd06bf86b48680204cf0267035f4031e10821c610080822e43e7202790ef48031c060204c10248803840c8206a10270828840d120a6101b8833841f02011104a08671402d2054e82b9c12840b8209c48331c198c0ae505c3809d8170c0e8206c282b9c15cc0db206be82b9c2104158a06bf016283314098a1cc50d62800a41d8a0681054886904008201c500dc823140c821b410d70813843fd2068905308746411020f010f62826e40d4603010488815cc1e8a1cd906d4829641a221f4502e3819aa0d8f00a10500415ce38c20573009d81d04095204b90f58807a20d8701e9025441afe10820ec50da281a043bd205338d20801040c821b410510822040276078101efc1d04060105738d2080104011e06410da0874641e020573009d4198e108206c502a286b140cc506938db881a4a0cc70663056280b1407bd0663836c8099a07bf1cc500148099c198a04c505a282a443d621b7104628031407be069306d4829640cc61f448349c1a4c0a6503df822c834441e8a1a5907a8814cc08a21de100c583fa2048f0a910f5881d1204cf1b4505a2877a436e201d282efc2a44020906938ef08079c0d2504378f0086804086e1b588337c1284040205c10e008174418020352821bc73041cc20436834dc3d04340106bb8548820120d2f0a9101a2413de09ee1e008303c0b6c1ce106a7851087e040c821b4105ec8130406820301072081a9a0d6f058504c281a14350a06b70542414ce027601410da0829841d421d45032081a84122204c10348814cc060206b904804148e10820523018081304092208810070819040d421b410270823841442068904f08351414c21d19044880dc410d2004107b0833840e020899030381a040a8a0263035181a5c02820da9052c81aec0d360d11033782a440a160b848337c1b640622066e8345c17440466068a8337c78041c02066f04a2805143c8a19d102ef8099c1f12044104988176a0bbf1e0100248177c1d81026785488099a0bbf093102ef4099e3c0202670402824c40a6205d1076881704072204a105c88091a04cf02670498814c40ba20851076881704380203910de08394414220ad1034580f7c1ff1026780028391404ce0971024141aee0b0a098500c283bc403921e850742871e40d0a0a910f5881b64150a1a85034d81ade0cc6062b02e381ace33a206ae8331c092c38020c01016181abc0d160487033141abe378205c702e080a9a0d5706450d004176e0a6205db05c84090e14f20242834bc1a6c0d2e0101068881aac12821ce902b981abc0002026100b48078416c201330e22831141d92008905c282114008a1f850cd4869140db20a910f58809141f0a05ef01258109c01760c210e0083604148a00b08357c71841cd2049905b0813641d721f5105dc86d820d570da9052c82a443d62050b012287114188a0445076480224170a0845002287e141f0a1aa9036c809840bde024b005d8308438020d810600834c405860fd100848171c0cc5050b8db88142a0d2f069703c241a6e0d3607850db881a9e1522050a8351c718434b2014104a0815cc0d3f08790dc286d820d37051105c281a5e15221b710349c17ac0e2105ff8e308040419d201e10d7483e4400020289073482c4401b21f510d8887aa204c71de905c081e020c0f08410e3080404117200b90f9c8044411d2016903034148e39b205230ed4836a43bd21a59052c8098c0bfe0693013c814440b71069382f380c440d260a8482f3c7804062201850778807243d0a0e850e3c81a1437320799000586804186206b10d9882024070a1b5902f387d620bff031102ff41a4e15220672827bc128409ee1a008335c38040d16066b0347c0284180205c10e00839c4040206868345c17441da205c101c881284017f0b910343c1a1c3d4105ff82dc81614130a01850778807243d0a0e850e3c81a140db205c70315819cc0bfe1eb1054880a14350a0a850460802fc36d203ca8343c7804156200cf046080c1c34010683853c86d820cc700bf01e98174e0da205310d988174a017f0e0100508394402920a010161802ec366206b103688214438020d31050883f443d020c210ec28160401621a5106c28046e350208c08131c38040cde05b902c282614030a0ef100e487a141d0a1c790342819cc3d620a910d4282a140db2067b02e3818ac0bfe00f702f780a14140202c3046086cc4350206d101318046a0c571c8503154171e1c021bc1079081704380205d10600819aa0cf71e010dcc81e643402048307a0815ee390a01790139c7d040c8700c10460419be0cde0643013981444120a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82903e3814ca0f87084103bd820a4392202910340869040c820a6103e381f0c0281079383c981994070207b703f7871a417520df90f428154c05ad07ef8420804040ef608290e4880a440d020041040d8023c368205e10411c3c040a3f051f009d41e4e0f26082303f381f4c1e521f810da087c040e021cc903f786e9210471da9041182ea43d0a031103bd4208e0ef608410414872440522068103f38206a0f27084103ff81e4c1eca1da903bd820a40fce1c9103408206e34820041032086d0413c2013b0409c75940e01077b87b481e6e1ce21a1105c881704380203910728828443b220fc101d9c008418a21b91019880aca0f270793017481f9c0766079b040540ece19020c2503b2874040e0206730d4486d94076507eb8348824020f2707930ed4804040fd61ba503f181f9c0e020b6501b281e041442064101108000409120c2100b9c1d6c1ca1079f873883da20f2709e10f808190436821a410fc081fda0fd70d010e6481e043f021b410f8081faa00e709490039800820fb701010eb280d940a9e077883cdc0be4011107d38e4483404374a0ba503e94202e1016079b03e381f6c0f26079e83edc32640a67053303ed81fde10820f8103c081ffc3522068083cfc210403061b41002087e041f02078103ff81a0417021ba505d281e7a0f370da903cd81e4c0fed079b864c814cc0f3607db8fc086d040f86013a8405c040410160c9903ed836a40a66079b051087e040c821b41011087c040276000300b941e6e10820f8103c086a440f36068083edc1f6c0ef61ba505d28204a02e71d650280805ca0b7f08410080871a40e3e06810d4881e040e660a210049814040c82049902df4204e00a2080f83c5831420ef70d010e64871040fce070104f086a243e020641035086d043482063101ac875c40d221e610fc081e0438d20df902a980084111200890ef081dea1017079303fb8202c0b5e1b410020876e43f02080f04208204c0d020b8103c0871a4103619c502938207e36e20088840dc1ca4398905af81a0822040b5d08178d9480c0210270841002087e040d020b8107944203e0ffe0e6502a0823840c8204c103d48088406021b0102b14202e374a0ba503f780e0c100f09e107848062a0f3f01830da087e040f021c8903e941e4e0006022106708190409c20a21007080c041e12079306d481e7a10070471038041ffe37021cc483fdc1c040992000083fbc21041b5201830da0801043f020f8103c0872240f36068105c086e94174a00510ed2809c40fe71cc106b283da20f370b4103cd41fbe00a20c5102c88730404e21c71064481fae0e0207e78594873120fc71bb1001781ecc18a107df8e8881da40782061102e0870041ca20a110610815941f8107db800181f5e04420f01067081904368204e104708010401c207ba83e9c01440f9f0c510ed281ece0b221cc1013841dee1082077b048083ca412ca01650340815643cca009100ac41dee3372077a83e5c15643a4907bb8420814de0a820d41073286ca40a6d07b7833281edc105207bb0001808841e0206410da0823841442004103e383e040f0207a78420815041a820091065481a020f7707bb035881e9a005f0ba50dd88299438e107a783d381704005d07bb83dd81f1e175203110f4241eee1c0207bb03e38280439b201830da087e040f021c8903e58308401d607b3051841f2e1ca207b382e080994398a003703d941f1e3e121f210e6087d041cc2072103dfc03ac184107bb8d3281eec374a07bf068081ccc0f871de1004441efe03061b41001b873120f770ba50dd88299438e2026501388170439820c4902c8831441c32012500b841ede012e0a110e00868440f4500eb82c0803aa0f671ba505d281ebe12121c8083d5c30441a8107a7873881e8a09d70ae10275805020f471c4107b4400be14620809001741e7e1f021ba103cdc04941bf10797816b87a120f270003011083c040c821b410510801040e56003301c141cae38d20ba90e3281caa0067084107c081e04364a003283c7c2e9412120c510dc883f4437620c65061041e2e3b22039105c883da20aa70a1103c1870040852055283c3c7cc41181010f86108043c118107838520828440b821c010728829440945056b8238815620b670671009041c9e0a0e01208395c11941002086501648019401320401071287e940e5502db852080b6c396102e38e8880b8a01a702c107d28048207071e01070083e240f4a0bf901fc86e94174a00510628826440b2205c10e608028404e20a0101d28769204ef0991013b829420e570841008081cac070600d30000808840c8208e10510815041a820c9103934034e38c2010106d281694334a077f8db880c9402b60d4081c1c7184070609a500d287a941d4a0dc9035286a940efe0469013486ca401a60aa481c1c210438c20101000080e0c04420f01032086d0411c21dd9051083fa417d2004102a0809a41d020c910d9483ca43c2205b30340822e43e720b790f74804420b6708410e3080ce437c21d39049c828e40b5203a90634816cc0ad5072b8e3080404054a1ca50652812940b9208a5005287c941e4a0469039581dfc04d21b2903928034e34420381006941dfe10820541047081904348207a9034086c940741072b85a881cac164a1b7106a0823841c6206410350875c43cc206a904a881dee0422032483bbc156438b21d248395c1cdc11c20e3101a0819040d421b4103d4818c400221f81039586ca40eee03a08395c2c840e560f2903bbc1ca41a4907738292804ca0edf01830da087e041f020f11049281dae1282070103708138405c107678f9486b8415c1019380c9809020ec71c61022881d5c18c21b6083afc3c44128102e383b480b8c0c21075b81f183da20eaf1c6103a886d4408a1075382a7867120e57072b042041d3e0722074b8ec8831420e8f0125034241d0e056e029a824fc06841562049e839fc088419c206410270828840e1200e101808789435220901071281e0207bf1a4100208190436820a210530822040f02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x799001d4215e3c020e01067882854390107cf8132809c40b821cc10de0839440b2207e683c7c78041c02078f0d248285411e207cf041f8210c10a70e7105c88170407221bc10728876440fcd07cf83f1820fa0f1f1e0103c780c243a1207f3841f876a41ed20e7105c88170407221c150de0839443b22028103b581f8c1841078f83c7876a41ed20197022d41e3e1c02084b841f8212c17e21da907b4839c41aca1a1105c88170439821c0101c880284382a0e5101f2834c414221d91016180a043722078f03f18280418420de5019883f4434a21de504f24212e109602c30050830043e4207f302e0870043e8207e304c883c840e4207e68425c78041c02084b0628826440b221dd102e0873043e8204a1005083d64382a0e51013880f44050207e30e3881f3c18421ab1048483f9414021a01009881b440fca02150fac4212e37621be5042580a04108f1c15040a830540b821c0101c8826441142041503f3c1dac1841084b87008212c372209910ee8817043e8200a10de083944029203d10460830841e6207e70d5882424041200b105008792410b1084b8425810c4118208470de04213e01fe04c08425c30841ca2084782e0839c410871da907b4420fe10661da907b4839c434220b9102e08700407221bc10728828443b220c510dc8820ec184202f78198810c405ee1a50841dc20c41ba207870d28420ce00520ac90300403ae0202022106ac803aa0fe70c010e00820540501048b838f81dee1992008e8407c19240a6102a3857081cfa0f170c010f90870043e820f21039080a0e050608c083f3c78041c021b9104c8816443ba205c10e6087d04094200a10de081dc404e203d10e388720437ca0ce507f28230414021a010798804c41ee20015036840c6e3c020e0100b9c31943fca043107e88230412121be5050081f3c1fca1a01009881b440fca1f5883b5c314437221be50218823020eb71e0105f281e24371207a505c482fe43c72018901f881d240eb61cd903b5876a41ed20e7106b286844172205c10e608700407220e5101f2828443b221cc50dc882b24374a07e300b9830843bca031a83b5c38040202076b0ed483da41ce21a1105c881704380203910050839440fce0d3105088764405860a010610831443722048906f280cc405120fd10d28832241112070104f086a240c8206a101108179400020807828083a420fcf07e703df819920ed71da903b541d6e3b52075a83cfc7514043219e50474420be13c2070083adc1d6c105d017380b9830840f3e05c1005080b0c100e0c6503c586e42100f0fd10698870040f85031b819880a9e13ca1a5083adc1b8c374a0ac90e62420be105e066503ad81dae0f16021e83dbc00041742070083adc1d6c0f7d04ab84f080b840c8204e1026081b840955082f8420820bc0f6e01e503b580a9c06360c89040386e44335204290e62837e416521ec90380827840c8204c10e9487b9419f204f90180835e403320cc90fa882a641dca00d103724201e1c020991020b81704006200a103f382804100e07008153c30841ca2072102e087d040ba209910f9086e44058602a6818dc1d6c014202c303c58314437220c65021483f441bf20d31018d87b2438021e850428814c40da20571015140c7e01421f2102e087d0414820991039080c7c1f81076b83b583ac4101d076b83b580b0c014205c104c88087a0ed70e010e288314413220a510ee88105c0b821c010fa0824c401420d3101e881daa105f082f03f186e940ef6048b00448054c191204710612817140fe609488245c0604184a008902388054a07ff0e49075880ffa054f0e0101538122c0da1082f841781dec106508378dc88089c1f81083380a980222105f1c61008082d443ad2077b03cf817041ca20c21024481b8c374a0471026480004044207b90d72833840c8206a10d708138414c20ae501728739401c2094102ac80c043c82082b8e92805641b721c5883bdc20a40ef508278244800020fdf0f09050041dae1402034703684054e034e03010d808054c0ed505338299821020f6f07b703bd41e5e1482079683dfc28c41ca207be8299c15041a820e6500934207e1ca203bf820d83f02070703610db04118e0042046302e241b1e1c020991020b8170419ca06c68013c30841ca207a102e087304141204e5047283f420f6f082903db81994004e0301078480e0c184a0311070087a143d920df9040582804021203bf03e18700401ca08a10240825840b2d07c38d0883da20b37059b02cb40e0e0112010106088350411c20e310570819040d421ae103188088400221f29059080e0c08e20701019082e843d2200008013c13040c8208e102a08350404d21f65018887a14004e0c250608802220f6f084102d786d0400820f6103db81f0c060204c10320823840a820d4107328207c0d0107c384208718402020f090d8086ca40ece05410470838c415c20641035086b840f52063101ac875c404421e61075483b840ab201590e9282ba41b721b6101c18158c09920f110f328000415520681024486aa411521b7103c18084434a208890e0841ede0e7e08e103208130406020f0903b3811c40705073f8420815040e6e0e65034041d9e36021b29038081d9c0a8106e3802887e440f9d080b805087c840b821f4104c881c8409470c510dc8871440f8d00eb858880002004f1ec906fc8009c01d61d810d58812040452094902e0873041ca2059102514009e14620e6102e0873040452099103d08009c372207c78214830820f27079303e3876a40ef60829040581c6e0e360a91033283da41ce20d6502e08730414620e5104a4803ac18421e81037141fde08e21b41000941f1e3b5207c703bd4052e148209910010820c418a107c78420820a43922029103408010436820881078080c04000607c700a5802220f270841064c81e4c059200990001808841e0206410da082884008207f703ffc72440522068083fbc21040fee1c6503e983ca40ffe0681039f830941902080b840581eda0f270793044c81f0c0ef6) (ReplayFast.packedGroup 6 0xc55018a4083e18221a31022a420ce38c20885049c83bc43f0a0f050013c0b4c18221b4106a083d8411c20e310db0819040d420395045dc75c405df1e6100c74230e0202084703e78230c05de08bf045d80004004e04890233422ee1c02002702e08128401420f590de083944029207e706108164414a21dd10e60870043e820191042a80f941a620a1101e88694411120867045d8221412720145064287e14106602d300f086d04008205330470838c40c8206a10eb887984042203b1002a8083a11770e01045d80b0c11be09e50df2869c4115e0fd1048482804042a00b1014080c6a11bf1de507e880144115d08678f008380419e204f1050a86c14110e08b103148219c1156012902ca82792004f0229050480654148209910d288314437221be504f28779411b60027042bc165410ad08db8f0083804345205f102ca81202004f0e01045d8235e11ae0c2103d0822841f6207210e608700407221f41056c83c8405b21f2104608668405861f9507e88009c1f2a079506944235e0ed60c65079083f4411a71c01060080b0a0be71e01020b81b440d8e0fe502f94233e0d4205e48465c29841dc206410d708130415c207ba8177c08841e020ce1032086d0409c208e10020803840a820d410d9480c0434621b9501f081eea11870105038282e541186080101774230e118602ef802880bba118f0a6100a040bbe02020c5104c8829440b821c010050839441a6202c3061081224115e000107e8808843bca0641012280bbc0e8908c3846183b8435c20ae106a08014418a20991052881704380200a10728834c405860c21045783f443bca0245060881d121187005107008314413220a5102e08700401420e5100a4834c4142202c3061081594115e0fc107e880c4412120a8501228280403c2021500a0802c43d92042907fc422be1c021ab106f2822ba0f5f01010280820440ece03008403c0d94100d08bb87ec809e4020a08bb0e3c81ebc117f01ff0df283144132202a782e08394407470565061041ebe020207af02e0839440fce03a306108294409121c0105088694411121a81041282e1418220d410470838c40c8206a10eb8808843cc20211000080784064907af84c88107e00a20c5081d1c718402021bc107288230418420285019d8122411120b85016986d0400820f61029986d8411c20e3101ca819040d421d71011087984074502d381a0816bc06bf1a3106a0422ee117601ff01af81704378208c1019780b4a06bf0a410169407fe03fe0c210728822840b821c0104c883c840f0e1b9080ffc3cc4066208c100ff86e4211771be506288264414a205c10e008394414220c2102b280b4a0e8706bf0eca81102058f02c703a1822cc108e085303e7822ec06be1b05020f40ede0d2a1a00820fc380400a20c5104c8829440b821c0100508394414220c2102c08360434a2041f07f887654076e02ff042182024093e0a0106ca80a040f5d035f812f878041c020a1501af8221c0c5208670455804a40b2a0995021380a9c0b8207b106d081efa054f0195052080a9a04bf057f0259422ee3c020e0106f8817c4116e05c104c88314437ca042701b582304060604228459c78041c021a65053286ec418a2099102c8829443b2205c10e6087004072200a1051887054378202710698828443d2a0b910455822cc1be205f10d108694439620821055882302116708b3045d8097c0d0d08bb8d1086944104204db046082ac439621ea107b483a540d2a1a94845bc28c41ca20c2102c083604046108b3870080b0c1fa206b10457c0a0414020ce50e4a4006e09720450820fc38041322059105288170439821c01005086f041ca2014901f2834c4142208c1061083f0434a20d810218802c413ca0a95010a87794083e0a0107e881684052a001a83f3c6f041ca207e68455c78041c020cf1050a872520f670c5103d987252078f0ae102a0400be3c0200510628826440b2205c10e60812840f620a310e0a8394404e202810e38800bc3b4a1ab10ef283084192a0da102c080f1a114f0741027583502070f0ba501c34228e08620c20844fc29443802049506988224a11371b39032080c6203ff01ff0de040f1e078e1a0081c3c2a84054209850534811a400a20386833bc19dc34a1089780948314211270e010f7882bc43c8a0895004a81c1a111f0e010f8a80a0211171bb1078a40d1e1c02071501a3421ce07a202bb0225c7d043e621dd10dc8421de10ee1b9104c8876440b820391008a86f04172208c1022587854108508778198821dc0b821b150ee082c5414821a5105e88144409270833018a8070210671ef105d8421de3782052a817bc174410a203d102e0870043e821bc105088774405ee1b9083c7c78040f1e08770e8a834540a12024906a4820cc3b52005102494176e0bb604408249c380418a2099102c881704398200a1008a81ec414621c150728809c43c2a02810e38800bc356209090ef28308414020da102c08124a10df053307188079c0fd706a10ef0868c40fd50877843b83144132205910528877440b821cc10e0087d0401421c1501388284407a2086f0ed48116a10df0883044380a043b52086f0371821aa10df086f04394221e3c020e010678813c410b1088383148220c10ae087e8441c0a0405861c710435421de3c020e010ed4821dc19e204f1050a823c410c6087f828a82b24058908638dd881f3c39020629042c8174407a205c10fa086f041ca21dd103f3421de3c020877022d8218c10f70a11048a8115a10ef1e010028821ac10de08730307c0b0c180206e70e00824540f32060e8439c780410e60667848a811240cce04408439c780410e605c10738800ec0f32057f036dc68040db61e148439c7804094201150d00878540f3202ce842dc216c3c01086f8f0080ac4056e043b870a86e4434021d9103cc810ea10d70ac505648185210cf06290d0a8720210b709910ec881704072204a105c88216a05071bc1072880a0a10c71e010e848116c10bf0a41050881704380204a10d088216e3402))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3008499c3244060101b38e88806ca125f0a59039c87f52114f19b904534058e020207d700b1819ca0f6f0101047082b840c821ae10260808843e5207b70180406ce036607de8495c13041f0209278320823840f4d0923827f82aa202cf054307c082d940f4e055f808082b8402de01df8d708204403bd01b380d981da20a371a4102608008a078f1e0105348008414820cc105088170439821c01025081ec437820949030882944078e0c510dc8804a40a36004907e481da20a3708c10fca8094403460b050f8281afa0b4f0ec9062287114004e078300c086a0411cf01ff07e04009e14d20783001040f1e3c020e01054081714345202548339c1d9c0e0206730f948399435c203c68351c32240d4600270ef48296411cd06a38e64816bc368200410fc083d840ec206a302d3821040a82053303dd839940982049107ea8146c0d020641035086b8404c60d450572873940ab21aa900808050415520da9036a8316401d2078507c283204108a004502af81b641709055f82af878041f120df900b3877e20abf1e01068882e140a221ea107388684417220fe102e08700407221f41005086f041ca20d31076887f84063603090e84802143e0a05f78188817da06370e010161814c40da20931050086cc4068e04050002802ea06c70363035f420ae04f608c082d3c210438c201010470838c40c8206a1026081ea40c6203590eb8879841d52030102ac8084436521ee10e92805640ac60aa906dc82d543cca1aa90db081a0436e208a9075c8704418c200d88473c210438c201010473832643aca0ed505b282aa41a8207e1036a823841c620341032081a8436821a410dd4818c406b207d50dea82f540ec205590e928679418b20e6503408186c0b4e00d902928734407aa00a882d3c718417721dd48473c16bc08aa1b4101aa87154008206410350813041c6207ba848bc718402020b510e6a8245c11ce1d69040882aa43f321b2902d3815040d4208e106ea819040ab203590eac820aa11cf07670fcc8239c1551091b85308010c119508ff82ea823fc120f06a105b84239e03c20784847fc2d640baa0641035082384092207ba848bc7d540ece0723046581cfc11c20641026082d640f5e05928471c210438c20101002b8156c00961b410020875143ac204790cea82e641ec2039904ea807540ec208e3048b87b5411fe1cd5047387d540d8a0b79047c816e40e020b2904838246c063508ff808080004160207010238823fa122f0841000bc718402020017048b800041602055f03804245e38c201010e6a8132402d20701043082ca41236014102808245c02660911048fc12e40221091b87708232c35c20917057080aba002f0017047586e54119606a303c24245e108209138e30802e419aa06c505bc823e40b7208c303b381c0406020b290260803fc120d08c3808082d443ad2081100a0829840c8203590eac816da002f0101000082c04002e07008471c040411c608c30371c00041602070103718005e004e0ea1077081a8435c21c550570811541daa0d408013c050412821d650f708009a0dc708410e30804040abf055f0e6480c0402de04c10248819040d420d45053082b9402820941036a86aa40a6600b9066a831621187084100808098411d61b95046580504102207af0d34814040e0204c1059481904122200190470835043eca09e90654872a41dd205430620823bc19021ad50ef2829a411860ad50482816540dc508c3853483b2400a20c5102c88294439821c0104a48284408b608c302ca8005a11d701e100a0829841dc206410d708130415c2054106a086ca405d508e3842087184020208e3047387d5411720cd50f9c823ac02ff01110cf4869a402fe02d48487c210438c20b51043281004000607b903eb8242e0d4200b9066a823e415ca02e502db40c6e108208f38e30804040ab6004b0477823cc11fe1cd5047387d5411720cd5036282de411f205b903b381c041652031b0483c04040282094100f0869a40eaa0b6102c58240e09aa08d4847fc210438c20101000082c040e02076500b7823ee1a82073f006a802e416f208df047bc149416c108f3852a86a14119606a28477c040411d60a55046580504128208ef000082c043dc207010eb28009e004e03008477c07841f0908eb847187d5411ce00cb8065816e211cf08cb039f8050411c2006f03d74032e10821c6105a881b1416f208f907aa8766408a2075500f0807cc028200cb02f24238e38c2010105a880004102e0b01038081d9402de073782a0835040e7e073707328304416f208f902dc81d543b321b5506cc40c6e14c20ea1032081a84098200110180874041ac10817808080004160204990380825040eca0a6100b7819040a8204c1040b4012e04420ce103208138411c20a6100708012a11bf0101058082d540fc20c5904a0803fc06b100278260811540c8203548111c047c18a21b910df28088a0ed7076b008fc75541aaa08c08419c221c360908ab8f00838041be205f1011840b1e058e08c30d328098414ca1bb10628826440b220a510ee88170439821c010fa081284014207b102aa86f0412aa094901388055403221df106988284407a208ab0419804140e0a0245012a80b0c1fa21e55008f81d1418220d41047082b840c821ae10260808843e520003038081d9406020f0904724047e03021c2902e283954023e06548419c210438c2083301b482304348a0821025d833a4004e08df0df082f84127203e1012a8168c3eca1c2900c34237e1c0208df0fc280b0c34aa1f91050080d1c10b108df816986d04008208df06a0814cc3eca0c1104428295404aa1c28846fc040416a208de8013c040416a20fd9013c82e1405a61b410020814cc11bf08e1071882b840c8206a10d70813043ae202210e2a879840d521f2907708084400060001055482c043dc2070101808083c0eca09510192420ce38c20fc10d2880c44111201810cd8820841182028504198237c1fb202790e3c82094004e0b84846fc0b0c0be61e010fc883c541f22) (ReplayFast.packedGroup 6 0x8c101df86f04174a05c107da8290439920fc1038080cc43e9200fa8561c2b0c07ed0a8b839486e0415150ac3814282adc15850abf8f008297c0dfe07b50310817e4024203c5037b86ed40c110ac38128810c418420261055d82b0c157e0a7b037882aca157f0abf07c042b0e0f020abf8fc086d0414f50abb8420804041e8a0685040c83e04144206410e9487b9409f202210000812643e920cb50fa882ed40dc90ab782cc8281a156708a700b782abe3682004103d34055e02021f010ea083c040e02015703bc42aae3c020569076080ed408810aa783c082a3c1f010aa385c081492120f084101808671435220371048381a0204cf1c61051081c640c8204e10d9c82c6404cd0a9f8e30869040372064102708746413720266854dc3d0413060a978fa087cc40c850a9386da876d214c70729053142a3e10820a6785a08299a15170a63034042a1e0bc21f98807dc03ec18410a83838c82a0c09c20879058c819a215071c61051081c640c8204e10d9c82c6436c21b85033441e1e1ca208a102e08700414820f2103c383f0214ff1c610d20806e40c8204e10e8c826e40d3e0668853dc1bc400ad0a7786da81eaa14e70761051d821e40cd10a6f8420829ae04420f01067081904368204e105108010401c2078107c08299e0d021ba10531c6a4406010a5f837f87a8214b71da101604295e0b6a06b50cda80efc3e620fc10520828440b821c0107288294414a70431062880ebc13690a378f008380419e201b50f5a83ad4146d0a4f835a80b12148f095f0dc840e7e04a204290119428de146e0fc10520828440b821c010fd483ea4356a1bc1052882304073e0a468525c1bc43682004e8523c710437210a43855a80ad2147f0b41034040e7e3f2a0431012887bc4396a039e851dc71841ec207610133c6d840cd2003505b0428de146e002105208170437820266851bc1594146e08a10e0083c8404cd0a378610828cc3b82019102e08730437820cc104a5428ce33620831045a428be05f200448515c32d41f020a27827c8190414410a2380f381e9a141f04b50714820ca14270a1301fb87104141e08e681dfc08cc34ca03be8509c0084148205c10de08230438820a12850fc122418410a1b8509808cc34ca03bf050bc257c04ad0a1387f88239c34ca00270507c20c433620c5102c887304032208b48503c040400ce00b50f9a83cd40e6a1b350380829a4351206a1000887104132e0ff105034265e04661a6501df8282c12fe09968505c2f4413ed0a078e208239c13fe0a03844480604166a0335060880c8213ff002105088700414a21b910fca825fc034500678f008380400ce0df10e9a824e43a120ea50252829a413b60ff104fd8008414221c01052887104043e08e684fdc710411ce083104fbc257c18a109db84ed827ce00420a4105088170438020fa905288710413df02330dc880cc43fca0d3484edc222407ee1f71041082f4435021f85078280be418220d410470838c40c8206a10eb88798412be07df0108831443e0a0325012c87784190a1c6900f340fde11821bc102e0829041f821c4101fb4019e070e0a39003340fde029601fe8119c0bec044d097384b58159412e601a301608264c046509738e88825cc132d096b8f008261c13060fc1076080b0414821da102e08680437821c35046040e1e00ce1ea5055080a840a6a1b49049a8229404820a69052083304142205c10e608700409420949030880e1c026a096b076080b043c021da101fb425ae3c02029f0682825ac002a1d110d00800143c6a0c550e34838d40c6a1c4502388304405f201d284b5c78040ed21a3504b54019e14d209b784db8019c13b609eb845087004040206be84edc275c13b5036385d2825fa13af09d70f9883cc41842083101b14279e3c02023501b48261c13c70fc103b482904346a05c104efc25ac3f5219a084edc274c13af0983035f4274e13a6082105e8830840662036381b1830d213a708c1006087d041e8206be84e7c20c433620f9084e5c11c40ce509c78420803ac1622064101f4823840d420d4105b88049a00cf099304dd8019a138709f90f9883cc405820c210568820c407221d91061a426ee1ca208a102e08700407820a410790826be0c960fc08033c019c058203c105688261c0b8203910de087644135e08c08033c780400ce0a3504fc8261c130603f707604019e11821bc102e080f0414820991003383f04137609bf8d32825ca13771c4100ff426de0dbe09b3835f8265a135f0f310f988308438a20c3484d5c0b4413e106df8250808040b821c01052081b7c004109a7845080304129509a381e081844130e05c10e0086f041ca20a1104a54267e0d7e02c084c1c12841306020084cdc08d4118109978f00829a4004201a300cf829040b8204a10de0808d4118205bb8e1a816ea132708210fb882f441d82096f04c34260e0b821c010520822841305098f846083c8413171c01045080e8a130f03c103088170438020e5105088260e01760fc084bfc29a412f602b7035f4239e065e08e684bdc0bec044e1a6504bd80efe118201ff01df86f0212f7097b05e88314406c7036304c8425ee064606be8113c3084029605c10de080a0c11820c5101138021a05f70e5104508170438020a4104c883c8405f6002084bbc013c056701b707c0408ce1182023301e0425ce12e608c105e083c8439821c0106b88228402e202b284b9c208417a2044f061a425be07820ad102e080e441ca21d91061080cc4186902b38159830d212d71e0107e0829040b8204a107d4868040fca09a084b3c0e14140109638fac828020c970ec1032580b0212bf099105288256e0b821c010de08394412af0a1104a74254e06d20fc084a7c3f041297056501b483084010e08c084a3c7184128e010084a1c74641286018a84a3c10d4106a0b6084a1c1d8416321b410270875040e320941078883e02127f0b610334800d40a490063803181e02029f19b9072081e040282014f0fc04164e02021cd502808164a12771b4103b0424de0ebe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8105a086e0411a90b47859582d0e38c2010100008021c04420f010dbc8190436820be903b942cfe10820a3b013382a7c36820f81034080d041677009105064021e108201010000808840f720f01032081a8436820a2101068010400a60087051d42cde06221e748043c3e04147e08d48341c1e0414420119032081a8404420691059740d7e1052035e8541c7184150606830e0686e1410c107d383e981e04144201190fc0819040d421b41011081a440bca1f010380871043c021ef1004383e240f121b8903d282e2417f203f904c480624181a074903c94021e010e0b2f808087bc416560001059782cce081a1db48597c7bc412021a310eda42cae3de21f49043a42c5e38c2010105a880c841ac2080d039d40ffe001a0b208043c147c10521da90f008021c00920fc90702814243fea03fe8043c021c163f02f906224021e142e00868233c26bc00410a17817c82112010f0087047882adc13ef0985058dc0bd43889008780808021c0a0200010244808cc1fe20b1a8043c240402ae008707fa83a44051209f68043c0114156e0a7b03c240ffe1d9202f50ef0807241202015703b483fd404c2080704c380a2412dd034f8de0839440292034f04604295e18a21b910df28295a06bf1ef101af876d20fa71ef10e4486a441a0207410cdc81f4c0fea1bf50d7882fd4131203f50ee483ed4174a00510628826440b220a5102e087304380204a10e0a86f041ca2027100aa8064410aa03e5050880ffc105200870460876a40cbe088b85328779406c709e5019d4197e05021c948043c691438c201010f7880c443cea0087053287794184219f502448350411c20e3101a0819040d421b410d9c808843bea0bd502f282e6436c2000107aa81d5c03e607548043c780410821ef1078a837d40bea1a010cfa827d40e46068081ffc7bc407fe1da902018021c0cbd03ff8f788230407fe1e750ed4800841f82036304e140ffe3c0205990ed482c3c004203ff04458273c076a031483e9c78040fa60a1705d28119c163e0b17002483424164f00510591c314403ee0528858fc7bc4196201f50f7a831440b221cc100c882154176208b48233c2a840542005106288294438020a11023383bd2142f06f5009a81804162d07d38f0083e240f4a07d2858bc119c162e07b3050b876a416370a37052b8291a142f1da9050b42c5e35ea0ba5063881454136a0ab70589c014c15ea1b41009d80bd435a907b38700800943e2a0c71002881eca140f0a0703c24119e105208a682b3c3f040ace0467052042c3e11ce03be837dc67141f010ad7808081de43aca0741028081c0415ae05250000807a43e9206fa8585c210437021e65027a833d2120f08410d20817640d021b810483833d20a3f0101051087e04012606410da0817840442051e857bc210438c2010103c083e0435220d0103a081a040282013b0dc082984368206410edc827540ec20a3b026080d6439ea0669057b86c44120e1cd5067a42c1e3e0202e10da0813843f0206e1003142c0e16ca1d650399423de0eaa0750857fc2bfc3682015703a081e040232071903508138417aa0b19047b42bfe13aa0761047b42bee3e020379038083a44019201e105a242bde38c20aef05b086de40a490aef851d8099c3682078103a08055a158f0de5056342b2e3a320761058c81904368204e10d208130416b21d41038c81e041f020741054dc2a3c0c150ac7810a802c2120f084103c083e04151e090705638024409e90ad7808c87e040d421b4100088750406420e4103bc42b1e10821e650ce24159e1f8200b102b38290215870e0100c08008414820cc102e08730401421df105008695402c100338d208130400660300852bc718402021ef10cd48295c0f0e0ac306d2823d401ea1f75056383dd2004f0f8105108190409820cf9027c80c041af20a4b8664875d207ef06410350829840baa060a83d1c2104154709e10d4487c040c8206a10da08690409820bd50fc081d840f020f8105b082a8c0d021b250180834040a490ac7856381e8c156e1aa501fb809440d4a081907c08292c3f0107a3816480fdc3e6202b10128810c41f8206a506108284410321c0107c086844023206a1000881e8c0eea01810e208009a0f4702d5036481e8a158f1c69056381a9215870ac3043282b5c153509e783c08298c1f010a9b808082a6c13ce06750dba82b2c04ea03f70513c094438ea081907c08289c3ae909e78420871843de209e70573c02e43e720b75000181ee40d420ec50434823a213cf09e705738000c04420f01067081904368204e105108010401c2078107c082a3c14c60aee8579c00cc1a0203008577c0fdc15d702510fa242b9e3de2087501fb82b8e02021ef10128810c43f6a0c21040c809841f020a210320833e409f20221000080dd415bf0d790eba4298e14c6005284f3c0fdc3e621f9501288261c13ce0adb85d4871a40d0a1f0504cf4279e3de21af104f342b5e38c201010f78835d412ea0d25056b871a4158e1f24856bc0fdc159f02510f92820641f020503003442b0e38c201010f7882b0c1aea05750252825d4159e03f7070082b4e3e6202b107e0829040b8200a10518809441a4a1f25040c83e04144206410260874a400d21e55006482ca4060207250e6c8260410120a008567c2ea4156e0f248561c2b0c15961ef1056786bc43de203f70f9887e5404a2098704f3c7ed402ea1e7504f380b02159f0ba90e3482adc158e06848565c7bc414ea1c690563871d2158701010f7882b0c1cea06750d3a829d40ef21d410da087e041f020275040c800dc38ea0c7505d280e7a158708410e3082b0c01721f39076282acc10320f390563c7104073d0ab387c08140c08e90ac3808087bc416a20ac3007dc21d401f60f81051087e040c821b41026081ea40faa1d290eac808843e0203f701428094408621fb506108098400021f49003481c0433ca1cc90180801d401c6051704ac803aa01f71ef10394820643f6a025101cf82e941f6a00370da0822043e020f010180804043de2) (ReplayFast.packedGroup 6 0x1b610d9c826e40c8204e104708288403720b3b83c082cec1f010b4f8e0682d3c16c102678420871843de21d19015c80a3416960641035086b8404ce0a9f0d9c817940a320f81034086d8404a61c8d0e0683a4409d20c610646879d2165701010e6a82cac163204e1038c81e0433720b568595c2cac10821c61008087bc402f6078107c08340409d21e75054186e140cd208610d86839a439a2070101f987c04391a1b4105cc8323215071c61008086d843672064104f082fa40e0205250d8682d8202f701010fc08099c36821b0d00bd42cae3de2088d0334821e409d21e7482e7c21043de2074103c0828843f020719032086d0409c21a41027c86ce4383202210f8082c640d02070102e787ed416560a8282e7c04043de20b4102e782ccc000105cf8e3080404361a05e10133819a436a20cb4851dc6a440f020a21008c87e040e320641035086d0409c21b39011086f540d2205e50f8082c64147607008361c7bc412ca1db48541c04043de200010d3482d84025e04e9046a82a0c3ce90a3b8e308040416560001051d86d84381a06c3043083904097205ce851dc0404025e1a69031f404ce108201010099828ec091a1a9103c08288402321f81032081a8436820bd9011081a4406821f010380812bc15370001058bc14040c7d0a3b8080828ec162e0b43028082a6c020207730565804bc33d201d68329c13a4080901d7817c8241c108203f781fb81a0403ae19b90e8081e04144201190fc0819040d421b41031881f5416b202210f0c86a8417aa1f010ea0815643f320ad681fbc690407ee0b708483c206416890b4380808000416860f01048382d6e368200528341c78040dfe1a01034a811020fa707d30341876a416b501338583804cc0f2f07010d488147c0f0101d7842086e041682009104838075c0a020b4285adc210416b6048d0d4881e04144201190fc0819040d421b4105ec808840d2203410f8081c040f2e04af808087354160201570720818ce3e220a0c83cbc040400020501029f824020d871c0d007983a4216b701010099820a414760b5b058bc735415de088d03d182bfc0e020d010fa482c040f020a21008c87e040c8206a10da0818c40faa1e19000886a840d5201570590824441c821de1058b81b0a16b70a9b014281dcc05320b5b060681e5a16b70b5b04cfc0be43f090b5b85ad87014011a01f502588267c0de2058484cfc21040202059904cf8101416820a6f0340800043482004102808190436820a210fdc81fa43a321f0d03c083c34025e19b90cf4818cc1889099f8e8880ad433820dc102e08730407821b5904cf42d6e02020b5b00298206436820f790ea083c04095d0b5b848382d0c04c20cc5016286b1400520b5a8097c04bc38c10af7834081de401fe1a4085adc2d6c10820101057b827d40d0203f30d2080104061a06410da082d0c14fe0a210ff482c343f7207e90e8c87c340a020781030683c3416c219b90cf4868340c6607850d6a8194c0b2a0f84857bc210402020af7018682d0415fe068102808690400820a7f032086d0414421fb903f4874643e1a0781078682d84337219e9031982d7c35aa0b0b0329c262c0d7e096b0220815940ca50af7842080fcc01220af685afc21040202030d05a0819a416c20aff0340821e434d219e90d20801040c821b41051087ee40fd21f0d03c083c34042219b9057c81e1216b707b504da4241e02020d0103c08288402320641035081f5404421aa104888000402d205e8859fc0bd408890af7857b81e040e8219b900ebc283411c20ae1032086b8416b20ee1030542d1e05f2078481f9c21040d0203f30ce242bde02020a210fc08190436820b59011087504095d0b0b8f00876540d2a006a83b9c210402020f81051087e040c821b410d20833e409f20b590110875040d020001028081de43f320d79018681c343fa907978f0081e24371203f900c487314020200530da087c041e020701000082ca404c2066503df817040de20796854dc718436c200870d9c82ce41ec209b90280819040d421b4102708288414c205d50440806e40f020a9b07c0428ee38c21b7905778021c381a050105a782b2c16c10b4f85a5803cc1d22063702d88179406f20641035086d0409821c19008c8279c169e07808577c040439aa0aef0d8681f840e021f01017086d0409c21f81037081e040e8207788099c2104029f1c6100808053c160e03df038081a040a3e078107c0834040e8200910dc082d04027601410da0829841d420e0d07b08275403aa06410350818c406b21cf50008804cc36f20a3b0d868235202671c61008086d840266060d03b9867a4341a1cd502ac82c2c0a1a0af68341c21043de21af105fa826243b921da9034181c0413c21f010f948190436821ae10d2087e0415c2078107c086a44167719b9059d41a0e10821ef103418722435220d0103a0866e41f6a0b470d9c826e40c8204e1047082884037201d6859dc2cec0d010b478e3080404168e1cd5059f86de4120e0b57033486d440df50b578420874640ec20b19032086d0409c21a4101a081c6403af068100eb828320df71c61008087bc410f20bb90d88879d40f6a06fb032087fa4161a1d19030682d84051219e90d06867d43bca0595078a8099404e205c10e60812841aca06bf022041bee108201010d20804340c62035903ea873d40d0219e5037d87834141a0b0b071880d040ab206a10da087864002201330306867a4341906fb84208399401220ab3067a4241e10821c61053c80c343a1a0d0d02868241c0d021a4105b8819040d420a2101b881bea120f09070da080d04121a0cf5059d83e0414420641008682d4e1cca1e0c859dc2cec108109078420804043f020e0d009983e0433d2009103068283411c20e31032081a840982063101ac873d4002209070d06815621317020104c58260a167f1c610db087034167e0b4b007983a440c6e05b102f280de40c8206a10da08130438320119002982d3e1f020a8f046a42d2e10821d19058c8190409c21a410e0c81c640d02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb46855bc2adc15ea0985052b42cee167600e28013c13040f52002701804038e142e018304bb8150c36821c89002087e040f6607a701d5800ca004f08410e3086e8419920f810013828840c821ee5067c813e438320d79032c8743401c61e8d03724038e074200e304ff4286e3c020e010e788692419e201b50e10823c409620e850d68871043b520a1a8467c1bc414f60a3b82a1825dc368200410fc081e9c02ce08e103b78062a16570b05054180e7c372106c383c083e040e5e0a3e8511c1bc403061b410020876e43f0204790cea82e640f020a2307c040e1e1f82041b01a7404ce024a05528511c288c0e5e0b6b8420871840d021c8d05b541cbe1082048d051281d5c0ea21b550dd082064151e084f842781cba00cf00510d6a42c8e3c020049068487f240c020051009282c8a0b4f19f90534804940f650a8785438040213ff00c901c641f4e19321cd9053481f4a076f1e0103a181afc11821ea1022083854076d01b380b4800020d070683052f81bfc1c2a04410eca823020fa7010103e98322416ca1cc903b280d941daa0781051087e040c821b41011080d043a8200010244806cc046606f105814295e12be0a568119c7bc43b6a035f86da8350201cf1e0107008039c01ee1a21050083f040d6208090520821c40b820391051883ea41ca2007104c0830841fa21bb1012683864389a02b1062681914089901b38f78806cc0fb607f50dfa86bc417ea098901fa8772433ea0fb50f3a8320406be1ad10119406ce3de201b303fa86fd435e20bf504c480fd43b921fb50cfa83ed43cea0c8101af813a404670ba5011983fc413fe01810587406ce16060829056f876a43c020e0100d98169c109a1f8902428021400ce0ef080d9c78040092004d0702814243fea1fc900e487e340c0202e300d980f1e174a018101e34169e142e02f902d3802240266038703c2404ce11e2013282d3c3e340f1a06f505d28169a02671e010700833c4036a051505d28286a127f093f0e3041f4e0fa60133036182cac14760adf856f86b440d090adf8dc681d1a14770a3b058381c0415be07810cdc8233c0c650b6b85c681d44197207548599c730403e209aa8467c0bd403a50adf828f828ee05ea06328541c04941609063380928111216571ef1009287ed20d871ef10133829bc0d860b41002f81c043caa0b2b031982a0c14750b2b859586a440f020119035081a4415be0101046781bee162e1b0d000042cae02020b2b037d82bde00020501057b418ce35220781051087e040c821b410d2082f6409820341031987bc414761ef1054981eea00bf1f01002f86d0435221f8103c042a0e16560a82856fc1bc40b7d081f86108109c103d08cf846782c04165601f38d4881e0414421f81032086d0417b2034103194233e02021ef1000081bec35220781008c81a840d220b17051d41b0e02020f810510804643f020641035086d043482010d0e7a833e409f20b590e0c81a4417aa05e50f80875040e021e5503618147c105208cf002d800040df60a2b8280818fa00b7005b00804233e020219a90d868000404c2050103bc873a409aa08cf031fc6a440c7d08cf842081a04119e0b3b0515807cc16a60d01056f80a9e1eaa0e910444876a40ace002101538290215bf1c610dbc80e3416520adf01c0868840acd0adf8d6882a1216a71c61048082d4c36f2038d0ec6836343c190b5385a9871820d871ef10361828ea0c6702a9031941b0e0d860101002d8163415bd06c3808087bc4361a0001054186a440d860b330480429be04420a6f05b3c1904168201d7851083e0215070841054183e04144206410d20833e409f20b59034081a340b1a0d79032c42d4e36c2098d068682d4c19e90a838f788206410e908cf828082bdc1f020119046782a0a15ef084105a08063415ed0a8384208718414420119048c8147c0c8206a10d7080bd434821df5028c81a040d1a0a830db081d5406c20c8c837dc2104020206fb07c08288402321f81032081a8436821a41031880d640faa1cf50eac80884354205e501a081a0400021ef100eb828ec1082050105b382d5e16ae1e8d050642d9e10820b638e3082d4433721d0102ac82d5c0e1a1e8d05da86d8438b204f5067a82acc33ca0e8d07488754411910b5f81b4808d4083101d7834682d5a0df70841008087bc4168208190340829bc348200410000819043682026105108298417d205b103c0872241a020741043a81de402761ce9041481bc40df503f38658802341c310a838e308094c191a003506308201a0df70a2b059d807cc0df61ad100e441bee02f61da9037d405ee35a21e8480f9c6b440b090b3b8d68806120df706fb07aa8201c111200210520833040b821cc103d1809c4167601f30e2086b4415ea1a850168817d43bca0f14859dc6b440f0906fb8d22817ea14571ad104c2417ee0f4605c1052083f0406d2098e83d1c6f041ca208c1061083cc4069d0b2b808086c341655005f84208278400be1f008595c040416560b4f87c0828843f0206410da0833e409f21f0103808016e0bc20ade8595c21040b9f0b4103408690416e20641035082384144209e1044881e040e0219b90580818ca14771ad10f3a404ce10821c61008087bc402661af105fa826243b921da9051d8173c16560267002d82d3c39aa1a8d033482d84006a1b6103d186d440e0205e102fd81a0416820a2a82fdc2dc4038a06a10d7083a64151a05fa85a7c718416860b4f033482d84006a06fb0db04016e10821d19058c8190409c21a41038c8016a0df71c610f78804bc0cd201690da883ed416ae0641051081bea16af08410d20833e409f2068106bc82d043fa906fb842081e041f021c890cdc82d040d021a410320827840df6070085a7c7184061a0b4b05a786d8204cf1b3907b0826e40c821b41027082884110201b9055342cae10821ef10fda82cac1686026705ab874640ec20b19032086d0409c21a4101a081c6416750b578f78813a43cea08790334829e410e90a9f8f7882a4a04cf08410e308099c169e) (ReplayFast.packedGroup 6 0x5c10e60839c4148207c50f508195c3c290be784608195c16bf0a4102e087ea41f5219a105af4195e00420fc100c086f141e62065682c1c68040ce2064502c142f8e118205e3001083f0403020bdf8700823041e621bc50f50839c4342205c10e00839441a620c21001282bc41fa105e38f0082904142205c10e008128434221ea10220838540bc50bdb8f00819c40c8a1f6885ebc6844060e024a80cdc6a0436d2019a85e9c00841f821a81005542f3e3c021bc10060817043e820e7101e083d0417971ea10355c0b04155606aa85e3c02ac11820fc10558807ba17870823018042efe1c021bc107908170438020a09060080b0c092d0bbb837880ea209bf1e010700837c43a6a0d3485dbc2edc0e02010101b28759409bd0bb780808278405c206410270808840dc20001028080502176700c102e387d041e82029e8411c208c020104eb8ef0868c409d6035e81a5c229c0a850a0f84408033406021b010d948749201df0a6f00014106e3a8a1d61048880442036701010260803840c8204e10e8c8338403660b608579c2bcc0f0101af80f4806ba01070083020d822da0b671e01052f81bfc0b661e1483dfc78040f121b8903df40e1e084e0d8101c341c4e00a20e1880fbc13ec02760cc9028080c02146f1da9036bc1b5c360a03d3051b80964080601f6836bc1b5c000602210780833840c821b4102708288401c209e7016241d3e0b42006085d7c6c14174e0a1301e9c7d3407a50ba787a68281411610a1382e8821441da205c10e0080e4437820a1105688119a1327025904c94051e028e0100803dc1f4c14ad06d7851787104172d0493818086c940d0103a783a681a0210ef1b0503c78765410fd099382018264c033d0a438f7080c02172f0b9704a68290c14d2087700f280e9c09260311058781e6c34ca1ea103c181b5a09270e8502778023c09161ce90582809440926007b0da640e9e11821bc102e086c543b820b1504c880e9c062203be843bc21dc1d0a03110509421de0b32087701428124c0b820a310ce083944171e0b05024580da4008a0ba705d74087e11ce095f010f42ebe175e074f038982a44175600ef05ca421de11821bc102e086c543b820b1504c880e9e3de20c510e2880c54074d0a438d8280f4c148608b102e8821cc046d0a4380f2819fc1d0a0a430245821dc050a087304198283c0c52049302e0828c41ca2014905d782e6436821d41009d8013c12820ce90389873a40b2e056501a542ebe06d2074f038982a44172a0ab104c082eac161e0a9501a742eae34ca018103c1869420e9f004f0da083d840e9d04938514839c413220c510dc88014405621f3104218124c0c110877846086f041e4205c10e00828a4132208a106288014438a2008b00ff8124c0c1208768521c2c1414861bc10790817043802099104508314437221c5102148022a0e9f08410e3086d84008a039503a881a3417470681009b86dc43bc201e706a042e7e169a068d0db080d340d0103d38d6c80f4c01750b978d2282e5c160a094d05cf82e8a07a70e5101e9820ca09df04ef042042e7e3a9a1c99007883a14008a0ba705cf8079408820b91053481d3a174f0fe905cc81904368204c10ea0804ec08df09410ef0811ba172f0b9705d18753401e20441073882e440b82039107288764401760c5085d1c29a403ed04ef86a6815340d0101f78168807dc18a10b9780f282534172e1bc107908170438021dc104c882284017604ef00788314214e70f6103b0829ca173f1c61002a81d5c008a1b6105cdc040436720f61032086d0414c208810780804ec128201478ef080784028e03008495c6da4350209f085cbc0b1414d20b97038982a4435020b950239c154c08e50b978e308013c368200410fc082e641ec21b6105cb83a140cfe06b502a1824ac13cd0b9783ab801540a5601f780fb813ba148708c10534809440a56099102e08670414850b8f81288290a09271b150ee082c5414821a5100c08124a16e70b730d6c867441862064f016282e3a1727069f05c642e3e158a0b8e825bc060438510b8f8d6282e3c0b8e04b685c7c6e640f32000a8327c05343a1208f1022d8193c05850b7381628331416e50b8b8005804241fa20d81061081b2c03020dc50d2842e1e3c9a0b8285b7c78040942011507288680401761e3102988176c3c120851076881a2c39821c0101c88064407ca0a1105c887a843c620b6e85c1c39340d010b6f8f0081934060e03b500ec87854378a1a5104e78279216e70b730d6282b140d5e0b6f0d98812da090f048702e9412de1c020a690405814ac096e0a0085b7c1b440ba203d102e087d041ca21dd105b742dfe0d2a1d9505bdc680416ef0e15046042dce37320799056282dca14e71c61034f829cc10c20b8d02288743439a21b60834fc1a7c38c10b738f00868040942020107a08170438021f4104c88228401821ac505b7c02ec0a571b910628809440a5506338f0086e640f321a00834dc7804018206af0fa086e640f32069a84ffc3804030a0e8507788280201c7012507cc80c12148f06f102ad428ee14460a1b0414828ec0305056f870082904198205c10e6080284349a056e850dc29a4143501ef80f78284207671e01002483f241c0a050900e481da4130e03c1030882b440b821c0101c88394414221d9101d941f1e3fca0c20859dc293400e20892850dc286c16760a5706224281e3d821a00859dc780438820b3b07c481e24371207a505c480fe40312074900bd81e4a16771da9059d4088e18a21b91011186ec40847042902114009e06d203fa859dc780416760027056f8281c00920fc90284807243f92076902a980f0415a2002102e080e441ca21d91062886e44106207c68503c295c140d039f81cf8291a14af02f900c1825dc0a8601e705574009e004e0183024586d043f02078107c082a3c164f0927026042ade348a1b608013c7804108200270320828840f020f810e4486e8416820301044086d040082068105c082adc00920d0900e48180435a20b26855bc2adc35a2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2d0d168239c077e0f9904f98321211cf1c610142827cc190a051107788015c36820b9907b086d840037001b07cc8239a00370073078287e1438c2039506688006c17e500738f40812dc0302007284f9c1ad41589020b87f88082a141705c105208025a144707d305114082e1a5a094d0105836a414d21c410505827ca0417020b04cf80e8c00420a410660828440b821cc10e0083ea41ca20949009682944112e071704ad8000c0fae07050e208688405e6025704d0814b418a108978db4838d2074704650496802ec12b60e51038b8170404521c2884edc17041ca200ba84adc29a400420cc1050887304380201f100968294412b605b5012b81444190a19b5030a8276c3b2a1be50f16827c204af02570d4a4256e12b61a95036c8095e1f32025684adc14443f0a007b06424082e35020f05038b87e1405f20c1106a08238415c206410d70808841dc2000302738050217cf1c4105f34118e35021b6902314110e3682004103ff42f9e14d20be70778825340886020b04ad836a40745095b84ad8008414221c010d0882944112e04408105c082c063608370738868440b821c010de08284412a709530460420de3d4203bf0de280ac4106d031b86d480c6c111203ff01648000c04421ae5022b8190435c20705058687394178e065b059086f041e0a05c1016a839c40d9204408379c05441b221e5102e0870043e821bc10d08819440de503ff82218082c07fe1a2d05c183c1412ae05c10738819ba12af1bc10728819bc34221c0104ab419be088206c9033742e0e1706044102ca821aa04170717054881c140cb60bc681ffc7e14020203ff07828060417061ea10220816540c2a020b0520817041ca208b7061081c1409120457056280004165204c905db8054a04170fc1032b8109c11820bc10e6081f143c290b838738868440b821c010de0828440cae08c081ffc3044028603ff009f81b243bc2044100a0839c41d420ee10370817040d421ae1027086f0400220ae1017082f1c06421f610380800340e090143842081d943eaa014300b786d041705031b818d8008208af0841078081f5c07cf1b4107268793407cd03a384208066c1e0a095b001082844380207170d0882534088604410364876540c2a1f8502388304410d603ff0001808841e0206410da082384170700410fb0835041c5a0b8281ffc04fc3bc20141053083a841dc206e1032081a8435c204e103188004415c202e106b087d8407fe070085f3c2f9c03360f0501bf836a40746095b8d38811041ce2095b0d0840e8e00420a110e0081c5c3422094d022087e143b2a02f906088185408e203a3022b8000c04420f01032086d040f2208e10020832140ffe0d4081d1c66d40745045780e983b641909037f81bf80084033e0a110ea68115a06ff1f710d3880dfc1d810be785f383c1404160da901a3c0efc0b6f05b700b5c27e4378a016a82dbc3f04130e01eb850880b0438021bf900f54082e041605b701b483f0414820a1102e0870041f521a110f5086fe4134103a383c8832120b6f08c10de082f041e42041502e087304380203910514839c404ca03c1052082b640c5a08a1060a8110400420fc1038b81b240c12088904a6816dc07461a2d0337c7e1417e702f9060886834161a0011032081a8409820221075082fae0282065f80a3825020b6f1ef10116828b4396a04e9016040e8e07460e490418816dc3f22065e82dbc32143f0a02f906088074c3ed207650e888295c3e0a048b03ff4082e00ca0661000183c0436820041018d800841f82098f01df81e44371a0c850f8281ffc14dd098f8de283cc43e621ea1073882e440b82039107288764418420831070c42f9e16a21ed505f38263c10ca009902008000c0f721ae5035086b8415ca02e50e728156404160a4105088170438021bc10d0882304178e1ea1014281c1401d205b68105c00841f82065700c082ba4084e08c1038286f0418b205c100748126a131f098f018d8043e00420fc1032b80604045a010e818dc2904142205c10e0083ea437821a11046087a8437f21bc504d042f9e1b520be70520828440b821c010de0868440c2208c10f5086fe405810be7801083f040cae018102138230437820bc105edc170439820e7103e28160e3c2a1ea084c7c263c0b06073507528129417b5058382c182f9c063605e3001083f040302020a818dc70b4185a042d018d4082e04160beb032b820b43b9a1e05071c800b43f9a0bf284c7c3f340f9a1bcd05e68178c131d0bdb870080c6c09bf048500428137c131f002107e08195c0302098e826fc2904142205c10e0083ea437821a11046087a84378a04de818dc7bc40b060be7018d86fd417b5031b85ed80f34180a1c3905f942f6e0bc6002107e08060417b6020b8f7880fd404150bdb85ed8773404150653832081fa438210bdb85ed82fcc3c0a020a85edc38e40417065704c74160e10820dcd02e686734139a01cd0f668178c00420fc1032b80604084e08c1076686f041e4205c10e00839c414120c01045087a8408820c21007481654181206cd0d6682b3415920b2907e8806a43c5202c30e9480b340c820a210e6642fce129a0be705f780234199a0bf30f508110403b20c45017c8160c041604c482c1c78040b060021060482f6c340204a10dac808040b821cc10e0081744141203c106148300411420653016080c6c120a02d70e8881aec080a048b03ff801ea0637031b033787ae4068e09c88329c194c1db209048329c194c091607ff016b81aec00f507ff83ff8210217b71e010420827d403420645035d8131417b605c101e080b041db2065304828122c103206810e48825da0b071e0105208170409421fa907d48160a17b71fa907d48668417b50bf385c880e443b2203f28105c2b240d6a06f504828165404150bef85f78178e148205e3011b42fbe1f82036905f5c780411821bc105e083c84018205c10e60870043e820e71056c813341e821ea102208668403b20bdb0d0042f9e3c020e010e10812c4119a0be70de082f040cb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d1044b415be38c201010f52836940b4a00f50752821b4085a056f001f408ee047600f702bd8302c0e4d003f8f5882a440eea0aa5032d800fc01ee0bc7033d87eb4070e1b410020829a414be0bd285e3c17bc0176019b05e340e1e3c0208410700822043a82014104a0833a43bc21ce9018083c241e2201c3050083e043eca1b71008486884144206410d2081a0413ea1a0103d680764070e1ad9005d806c41ca205c1002c40e1e09a601810d4080e1c103d056f8f00821041c020a050fa6801b40db207b50fd683eb41eea00370da080d0411021d4100a08250419d21de1018083c243c820f1107c0828840c821a410f5882a440e220775055287d9436e2065b001f803dc0d020bd30500827d40ade07ad0d00430be19221f108615c210414421f81032086d040982034106a08150400471a310db88008a0eff084103bf8120e0a82011f8f4681a02013f0f99060dc314438a202d10587409be0b8204a1013740e7e024a039e82e1c77840281065383c08194c151e0fd50d7086eb4042106d384a083c4407bd094f8050830043e4205c10e0087d0414820f2103908253a0ca70f81032981e0214bf0a5f0da087e041f020781032981b4a14bf046f0369c04cc0d490653842082d04151e0681026083d441952065285f1c6f041ca2094a8135c09ac0dfe0be303694304e14d20c128063c0f140ce21a008609c71040dde0507060941bbe01420c010f908170438021f4107388290404020f21039081bba04d7026b0050830043e4205c10e0087d041ce20a41010083c840e421c41062081bbc154200c68377c02ec1f820021037381bbc14bd026b8283809ac14d21c410609416ce1ea20de08135c2d2414d20c410e20809ac14820a1103288170438021f4102508045434221e5102d9409ee04f61ea505d680eb4126a1b35051c876b4114a0d050e22829a405ea026b05c1829040ca204ef02e087d0417c60c2700508794408b20507009087284388205c2813dc09ec1836050702bd838040242009f0e508280417fe009b008f8120a0cbf0f01032f4309e17ee0b830611c000c04420f01032086d041fd20f6101d34307e0ea20fe905cc8190436820221032fc000c0cbd057b837f83d040af6003e860dc0544047605c10de08047a04f70c01013d803da17c70a690135829040b8204a1037f409ee04f6011e8323c046c004106f38daa82e32180f023b009083804013e1ca105ff818ac01ee0c06808dc046c09ad06d38250808041e8205c10e0087d04148208a10060818ac08a7094b04c14303e02020e75033a836b40b5a1a750cd6826b4035a1ead075680bd40d5a1aad05308303c3a810c138f008305c13b60c130310804840d060aad015682ffc0c56045301b48252c118206d305088680438021a1101834114e3c020fc104c18284434021c0101e28114a17d703590572819040d420a61024881ee417d5011b87e0800841e62011a8341c39440f4208a102e08730438020a29073881f1404020f21031581a0a13b7015104ed81bca182f0c17005d839441142072102e0870043e820151010087c840c42064700904305e0de6062100908305c0c56019b05f14305e1e4200c10e0087d0418020f410323c78041c021bb50ee28191a18270c0b00904303e0c821b410d20813bc14e50c0b87008027c39420bff031581a3c180f0483004d82802180706e7050042ffe3c020e0107908030438021f41060083d041402009b0d0041bde0c4201210dda877140ded046f84408750408de01408539c2e6414e50bfb8ea08250417870499066482f0a17ef02f505cd8197c1706066f8da082e64074d09578080872b4195a0000808bc0504022e04ac85c1c0104011e1b41044083c04028e013a8579c66d415e503a784208718408a20b8d01ca83d44074e1b6081ffc0284063e05c100a5420de09de02f5002086d040cbf08810ea083c040cbe013a81a5c1bc4069608ce850dc288c1435031b812c811a407650b8785c3821020b97053102e581b421047082300c141a0e0d060440844bc18cc112e1ea0812bc22b401590897844b8110212b71f2d051141a0e3c0206210341816cc078a0ff103044225e3c0206d10298811243ce21a0081d1c78041f1207890421876a40105001b82598199201071c4103cd427ce3c0204a10de0827ca067f03c1030882b440b821c0101c886f0414221d91046080cfc1f81030b81858000a11270f2d05048224a14af084106a0815041d0200910180866e41e51037381b98238200e70101005a87cd40e0103278f008380412e2032684f9c2304146a1a00816dc3e943401021f810f8141c01420c0102e08700407820a4107908119a068f0a6901bf80d1a043f050f0090428ee3c020557051d817041ce20a4107e080b5c06d208c105e08030439821f4103e283d040d7e0ec101608768411cf1a010f0a80ed40bf10557836f81afc0b7506df84c5820840dbd099f8dac83d0439821f41056c80304133d05bb8f0083b040b7602c0851dc3ea43782099f84cf823020b6f037f02db82f3c118107d383e9828ea17cf1e01070087bc4109a1f89018481cb434520df102f8874d4090a1b2d044281cd412720fcd0d7883a94094a03490cf882cb43b520be68105c30443ec21b29010880c043bc2032506f0833441e190a1b83e98286a132709930105426be02a21e5102e087d0437820e5103288253a041703bf03c38082a0a1f015106c8879440a1e05c10e0087d04378206110328826ba0417020b04c383f0405820a110fca8155a041709c304fc8068a17cf0be700f28082c129a08e706d4829a43882021f01df4239e14d208e684cfc0da4046a09a08473c239c0132000304cf81f5c05b508e784cf8239c13e605110642801cc0fa60a570fc2427ce1de21c410039827ca05b70705016d8282e11820a0b0de040b6e15621b21016d83f0200e70a91038b81c1400e60083040f427ce38c209f304bc80cb400ae1b4105cc83d841f3203bf058780a1400e61b6107828006c08e20bf381638185213e70a2306424239e0b6a) (ReplayFast.packedGroup 6 0xf0105798000c0da5039f8fc086d040cbe0444859fc77940b2a0f148397c7bc417ce072f059d82b7c024a0b3f0fda41cbe3de2072f01cf87ed20e5f046300f2825340e5e095f059541cbe0e5e0c1b03cd80ffc13220a510ec8877440b821c0101c887d0409421bc1050882b4407a20fc100108192c0abe1f2d037686bb4075205b903c282bb405da1aa5079282e0c0ffd055f80fb8232c39da02cd050d4232e0586089680fbc1a14090e1c78850dc3f6404f21d6d0fd6833b41d5a0b8502b7c2e0c170d048781618121a0e5f0adf0f968038a08c70463039780e7c09d9046381cf823b20e5f072f013b8306c16560adf009286b4401c60f39063481a9438ea1f2506b6803b408c6009902b78111208c70a7b0da0801043f020b99002b8118c1435005780328000c0a8602a387c08249c0441072f839780e7c18d1072f839780e7c1e71072f839782534054500a38080822043a8200a3073a819d4355902a3815180e7c1ad902a3815180e7c3e4902a381518015c073e06a48151c04041cea06750e3a829b434c20b0f053083b8404da06410d708690405450057802b86d04173201f7056f82cea10df086f0465814cc0b86055e80fbc166403ee0003004180e7c08890b3b84af8306a03ef0221022b819041ff20245047082c3c14ee07448397c2a44048e0b0f07fc4286e04ee0c1b00928286c0889092b8f008068415621a010460868d405a2092a82dfc01443bca05950e384286e10820a1b0e96813ee14de04fb05a086e840d0205bf0180813040922064103508288406e21f6d039781e0209f7010107c0813ec14421f81024c81904368200010260807da14370a1b0527c1ad416890b9f84208718408a20b9f05c64020e3c020e010041833c409e201b50e1083db40f9a066d0466825140ade0b9707cc86c14149e0a1a8041c040401060b3b03b6820b43e6a0f350db682db406da1d6d0463801cc0ada0277060d804941ada0bd30320833e409f21b3906bc80e9c147e09de85e9c238414c2014104a0873a417a50bc784708298406be0a5f82368050213bf08410e3086d84072a07510d10805b40d1a0fc10340829041422054502e08700413be024a8039c2a440a6608e105708190435c21ba901ac833e409f20b590d9c875643e520ee106bc80e9c00e60941035a87e6416a20a3f0e2c8749418b20e650eea4231e34820b71032081a8411c21dd905108278414c205d500a08250439d20bd302b682a4400e6035f0cda86dc408da1e110fcc81d44044a096c85e9c68841f820a4102e087ea41f5219a1020c834d402da0269011dc1d4408da0710859dc04041676023b02b782f4c34820b830320839d4118d0bd3823183ab40cbe0c2705cd8050c00961b41041287de41cb20b0f06bc80c1417a601050299821bc123607db00f342f4e10821c61032d82f4c14be0bc68231c118c04ee0c1b0092816ac0cbe0c2705cd8050c06961b41035a866d43ef20e5906bc826d41c0200510389803143e8a1de5050583fc4086200e7040f879b415850a0b8e30828fc36c21a450505416ae10821c610080839d436ea1c7500a0829841dc206410d70813e436720ae101d380d7c147e1b710db081a04072a068d03a84118e02020463073a829b4028205ab02994118e06961a2d035a821bc1189056f878c874b40add0a3f8420871840eae1b5101b083d44147e1fd4811dc08ec04d50b3b87008009405e21bcd06968050c11260b3b053881704072204630de0821c412a500838041807ec1706082d04af8027a01071bcd00414154e0ec603b080fdc07ec105a008387cc8020a02870c110f5880d7c0286055280fdc3e6403f500f78504834c40b821c010250821443422089680fdc380401060025057880bc403f61d2d0d16821bc35f200f70538829dc0aa7055300f3403de08c600f68437c14cc10de08a700f34020e013e008301ff826443ba205c10fa08128407a205b280fdc3804004a0af10178804fc08c600f701c3c6be411c70a910471403de01ee1b9901c3404fe0e160a7106088050c027e0553864c8229c06f500f7823180e1c0c66043783cc83d04086e1f4105588190a070f05e3004b415be3c02056f0024834240792050906e487fd41706065f061382e6c36820c790edc87e0433aa0b990fbc8396414d21c4106bc80e1c0a0a0f99034b839b401ee055304208718403f606810346830ca03f71c610db883d440ec60757008b86d8419d204b900548688439120fc100fd8070201ef084102a9803dc0d021b7107a881d8c022e1de100f381c44192205ea807bc31b4005105538fe48154c012d038787c081e040e5e00530014415be0ade0387065880234010a04b105e682e0c0cbe1b410e3687e0417320a690e208386413221d910ee88170407221f41025080284172203d102d981c9c120903878f00821041c020387007b833c409e201b503e6823c40cda08cd04a281b5c1706065f0da0876e43f0219d505cc82a0c1f3206c30d8240e1e3a120be6807bc03dc154202a10ed6809041706065f052082844368205c10e00871b43f020b9902508028410a21a110e20816cc0e4e0d0482d9c0b0c1f320896807bc040401ee0e750d368050414c20ea10ea0819040d421b410d20879843f020a690e20816cc15220a6c82d9c210404ee1eb101368196c178e067b075683e04183601250e3a82d040d021b7102d9403de1706065f061382e6c36821c6d0fc082e643ef20e5906bc803dc04ee0a690e208027c10821c61069687ac40e4e0825032d82f1c161e0bd301828297e14820a1102e0870043f520fa900968668414be0681034680e1c186707510fea80e5407050a5f8f00871840a8a0f510d4a81d5c0fca00150db086914015609a081c3c31b436890727842083e040f0201d30d1886dc40d021e110e46800cc181707510320811b4118d00f7853482a44048e1c4104a782c3c1ff2057b008280b0c01ed057b842083e0403a6012785a08049a161f013300928008403021a810587403de013e0f9904c887744010605c10fa081284007f)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a31060880c04350a0f090064810741716070102b182a14122e020e83d5c38041cca0e810542818cc0f32067b02f38128404021e6d0e6c867440b821c01018081a6c04520a09052082284098200bb032082e2c11c207ab0d42430ce066e0841031981e64373204a1010083d040b821c010fa0820740ba200590114828243b820a41060082284018202c3005d83d14186605ff0320823841a821b710d18830440d021a85002086d04110202d3018082a141e120b8a82ffc210438c21a4105ec8176409821ba90e9486ce41ab206810db8835041c620341057081a8436821ae1034881d841dc2071303518015411521b610142823040dbe05ff012186ca409b105ff854287c440bce0c910f20824c40bfe0aa88619c210438c205410470838c415c20641035086b84348204c101ac82d64367206910f9483b840d021b71038981c040d460c89045483f4436c20285046081b7c18660a850d10836040bce1a510610824c407250c3380808245c01a20c3300004114e062204528389c38043ad200c90180873643bc20a01048086cc439120858861bc144405d9048f842080404091e0c37073a819d434da05ad0d3a866b405da1c75055481c4c01ce0bb3053083a840c8206a10d20879843d5a0a1304fa81b040d0219c90db8801541bc1048f8f0082bb41ada00e703898284c0c9a048e861bc30dc354a06a5035982ecc0bed0a138f008284c34010c37861b81adc064e0677027683ce43e4a0c6902e9419de0cee1e008627c040403c20d5101d842f7e0c620359046340c9e1e4a03a9019341ade15221eb1038981adc1ff21ff90469c092c11a60bde835bc039c091e06b68193c7804064e06ed0276819de01ce06770d0042ece07820ad102e080e4401420ed1024341ace0d660bb2833bc0c4413460a5a8193c174c0b720f3903898039c091d068b87008092c0d161c010600834c4142202c30368814c4366203270500812841e82003102e087d041fa20e71006087a8408820ab1000e819da0ba707130f00821040ba6068500738313c34020f4503c2827d4115a0007054282ca40cd605ab042086dc43fda06a30fb086ca407c606410586827840fd20701012786d0412a5024f8e30876e43a8a021907b08136404861b610d228093c350a0b7705ef8121c33a200a102e38170411820e71030bc38543d41024f82388093c33ca0fed00d440f8e38c205d90260874a4367204d901808090c39b21b6102e38691411820e150f5080f8c0c2d06a38080823841c6206410350875c404421e610108870441bc20889040686ba434a200010574839a401d5066b84208718402020337033580b4c11fe091b048b819cc0d0205330da0800040d461b710470838c418f21c6d07b0839a40eca0471032081a840f3e07ed0eb8879840d5200d10108802dc0a5e1b608003c1a2c049600070243419ae34820041032086d0411c202d306a0830440d6d0373804c8000c06e61f6085dfc2ed417190c038601818a433a20bbf03354316e014208510d088232a18af1ad9005d8314e1ca208a102e0870040ba20e7101008225a189f0a41050881704380200a104288121a013f085b06288027c37210b938d2c82e4a1897069f01d34311e1e1a09d101924310e115a0d2482edc0b0c0bb5015f8d188057a187f1d990df6430ee10821c6105a881ee4121604568203c2a440a65068f834581a3c080d0c37853481b0e3c6204170205c314405a21c5100ff8102c11820a838de083c840b821c0102e883004080d06d7825982a1218670bed01f64027e3c020251021480a0c0f1603cf82e080b0c0ba20e7101e74002e346207108509c284c058600a106008170438020e7101e083c84060f1e010183811043d4208c101da86fe433910c038f00838040d1606d1029886cc43ce20b31060142dbe02820137053083b840c821ae1026082b84101f054106a083a0405d50a138f0080c44142609a3040783b0210b71e01020b879c410b505d382e9830c433a202c305b78002a03f71a41002081904368207e904a9c22043e1a0ac381808207e3bc2021102c74123e3c021a0102e980b0c16df00a102e080f0414b505d38f0082f7c0ba605d10f0483b440b821cc101c88128437820e0905c882b44340204410f5080edc0c8a06090e4c867220ba71e010700814c40da21f9104988174c0c460b6f0d008002c0b821ded0e98828a41ce21a0905048770407220fd10220837b43812060902f6867b43932048e85efc78041c020b77029881b441262062305b786804001605c107a0874c41ce20a09052087d041fa204410060830243d021b6905ef869420c471e0107008112402621ea105008188c1ce10b778f00817441da205c101c88128437820b910d00811043d421b6905bb4296e06220a5a8073c1284040205c10e0081744180204868189c78041c021a51032782904142205c10e00812840142085101894282e058209ed011a825aa0e271e01070086b6401760e51045081c840b821c010fa08174404021f21018940c3e061e06d082d5c07b40d0200430f764277e06220073060d4094e02020aa90664812640422030100008163c06ca0253078642f4e064e06d084c9c01cc3722031104c9401ce0622095e82f9c0c4417cd06c784c8877440d8e05c10fa0830c4094203d102f94231e0ab201588041c74b40e4d064b853d86d043f020a4f01a54127e15221eb10122868841f0a1a5105d586a04045e05c104c8814ac08461b908117c3944045e034e8017c78040446099102c881704398204a10e0a86f0404e205bf0123800bc3b2a06950460802ac093e1a01012883bb407f505bf8140816fa11171da50e4a87654111608c081cfc7bc415be0125007183ce418d204ed047687ed40d4a1c750f92835b401da055f027780e7c0c95055f85c1811120c9708410fa281ad40f020f8101a586e0401320f190340832a403a6044481a5c015c06950b2b8cda81e041f020b810680800cc0c8208e10eec87ee41fd20a61059586d04008207a705b581c9e01320f19039342cae1102) (ReplayFast.packedGroup 6 0x139043687474000202210780833840c821b410270823841442004100708114c0ffe09928229c0cdc14ae099384c986c12037701bb03c042f5e062209b680c9c688403260bd68201c100c13be045307b6825ca08a70453009c825ce0622064384d18155e0d7e055707a08260c3e82036903214114e08a6031d05cb4277e091e09de819fc040410de099b8000812641ff105bb83ff82a9a019f1ea102208033c1562006a81e9c0f4c01760e51045081704380203c1010083c84062202c102dd8266a09cf0d41027382dba0d5f0a6107708190435c20ae1035742e5e3c020e010678813c4036a086d0e8e819b4119a094505cb401ce06220073019f825ca0af708410e30815ec11721f390088834720af71c61008081ffc0af6078106ba802940a3a0b81014fc07a40221058f84ef81e12188f1a3106a0823841c6206410350875c43bea1e610108871843bc21a3106238163a07a7031102db40c5e114203168201c0c44068d00bf84c8876440b8203910de0802fa060f1e0104c8876440c2e05c101c88680437820b91056880c1a0c2f09910ec88170407221bc105c88185c118109df8449829a413bd0423862886e440a561c5102114114e08a606be844fc227c1e8202b70139425fe0622097e844fc12841e8205c10fa082904132200c10dc88314410760bd101914248e020201ff061080d3c39d2048904914224e3a0a08930e348170414d219f90de08227c0a55048f84bc8123c123a011d01fc838140c0a1a0500c28267e14d2031102888267c0b8204a10de080cfc118205bb020182b4407a6019e819fc3fc4046a033f01604267e3c0203c1052083b0405820a5b07e08100c138209ed0f0e8267c3401064f8e8881444058203c1030882b443fc205c10e0080e443e8204a10de0828441da20fe1044b87a8435b20fc101bf81baa00d71e0100ec86da400d5048f824780624181a1e850188829a40745048f824783874178a1d09047882d243892098505348193c08b60a41050881704380204a106248214414a2029f01eb86e42091f048f004282f9c06220ef08247c123c380a04b102c2878041c020a6901f980d9c13221dd1020b817043e8204a1005080f440586030e8247c123c0cfe01c9074282bb405da1aa50792816e40dda03a905348271c04160784804fc7804013e031a8345c1b0c0d1509c785488271c0dad056382a08238415c206410d70813040f520b59011087ca41dc20aa902b180c04150e051282b1c67841e2205628105c082c03ca0703034c8210438c20101012986ba403c21de1006f8123436e2033706a08000411c20e310244819040d420783026081ea43ae21b390f3080c0404220ba102bf82a14365203a1010e803ac15d20bed0d2886d84111208a90e084037e01be06410470815041a82046d010d807ec0a6609c6810dc6ca4138d00df842080404348204c103d48088406ae06810180800040c3a00de8381c7a64133206410da080d040d5f054106a086dc4346203568129c094c138f057f054240d5e0a3608408129c21040202091b03eb80b4c15521b41066481264008204790000814cc11c20e31032081a8409821d710348879840bca030101088094c3462035702c74082e10820101036b812cc0d8601f701058246c0fae02d30da08010408f20f610299823841c6206410350813040f521d710348879840bca021104e38094c15521b710664812641bc20301000080d5e144a036504804271e38c201010d74807843bc20001018082c041e121b2901d080a640c3a021d01ad8271c04fe0bed02e086d843782035680fbc1a14101602c300fb81abc07a2070302954082e0416021b034586904008206410da087ee40fd20a6102d8822043e1a0f0101294086e10821b710ff686874043603eb0554833240932081f018040fae14c203eb07504207e0202081f0320875c40442021100008378406ca0db1048086b843b61081f808081c240fd2081f048086eb406ca1ae10d7280002043704c107ea8190435c207e90dd68086a04170841008086ba403c21de1010586ca41cca0a1d0180813040922088107ea803840c8206a10da086b8409c207e901f480104375a0ce103408084400021fed0e08812241602088903c18694415d20b110d4c83d1206af1a4504604082e04160841008086dc43fda1f610470838c40c8206a1026081ea43ae202210f3080c04042200010e0886c040912088901d081e0c043a1a510574803aa0417010103458690416e20041032081a84368208e10fdc81fa4383a0881060e87c341e02020b01808156400021a85078486c04141e048901d082ba405320bab01ab830840666027e8345c78041082068104fa80c6e340204a10dac80adc17b503d381c882f440e95067f833f81f4437a203d3018d8780408a61a0081e9c7804349203d304ef419fe0636067e81a9c25c41c2a1ea1073882e440b820391005083b4406a50c03860181a2a0cff0a6904c940c6e14d20311018d4096e3c020e010d24833c409e203d305d38174407a2087302e087d0437821dd1012d4123e3c020e01052c8123c34920cf1027883a140cfe031105d74123e3c02048f002483f2403921fc902e580b0c014205c101e080c440ed105cb828883804339203c1056881704072200a107688172a091f0e010247807940f560a910f5881444350a0a85031981e643732067b0250808041e8205c10e0087d0404520a09052083004114200c10161802ec17161e6d02f341eae0f560511057641eae0f560c37061980ea20f5706ed0619c0a7c08a704a1010083d040b821c010fa082904114200c10229430de186e0c33028881e12186705110d5283c940b7206850619822b41e890c3384208718402020c3304fa812340f5605410470838c406820ae1032081a8436821ae1031981e64098207a90eb882d64044206910e2a877d43cc207610f9483b840942020107a0808440b821c010fa08174404520a09052083004114200c10161802ec1e8a0917038981a8c1e1a0cb90e688274401b203250734813fa122f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x979062d8256c3682004101f5820a417c503eb8420804040f0a03eb00f38074c0c820a6100a08250403c2068a84adc2f8c1052095a8033c71043b5200668085c08040216076a8415c6f041e4205c10e00817441ce20c01046542f8e00420fc105f180da40b8205d107388232c08820c010d38820aa00f70a8503c282a4410dd0bcb87a282f2c0f090a1f800080604143d0067803380614130a0a69044f82d1c10820101003d825e40c6609c7012f81b5c103608e303c280fac03ce01530eb48074c0c820a6104a0805041022068b8345807dc3fda0cc9024c82b0c000101d384208130406021b290fb086dc418220681077282f7a00f71c7903c282e0c0cbe07ff0da0801ec1e3201d30db88014c1e89006783788019a103700410da08208c03060b01040d4019e00ce01e50f9682e1c00820b83024586d04070e0aa10150805341a0a0a69018940e1e108a0a6901c38097c1709038785c280914088a0a9105b98060c1652081a8033c380400ce0025057887c5405e20605053480e1c1cda0a2302058189c34a208890422804fc014e0413021bc18cc373204368209c01ac0825040b8520828440b821c01025086f0434220143831981a1a14471d05051181c9c1089006785348019c08b60c5b06828288c0e4e1c448033c227c3c0208410e308019c028608e30082809140c660b9b05c18309c0cbe1b410361831e417321a0104fa81a041ea21b7103ab86d84348a04b9030b802a43912040a80a1c040404be0b8505cd8309c0cbe01430d1086d04104a0bab05cc87de41cb20d7903a78314437220423014480b4400a219a901828130c193a088903e3817041ce2049d02f78122407360f1902648012c000105ef8f00830840f4208a102f78730438020d710790805c412560843062a8168434020e9501b540e6e1c0204890ff2810c407361b45014b8230417820f210e60870041cc20fa1056c81334045e0cc9018087364140208090015811dc0342044c8117c718412821d7502bc829841d420c6d00cc86d44113a06410350814fc042f1b610eb887984042d07c7872881f1c045d0067851182a443d620727012283e1434420bab0033831440e9f099102c8829443b22027702e08730438020391051886f041ca201f1050882e440d0e092b06108694410860d8103a74019e175602d1003382cac14421f8100498190436821ce90260808bc0b820a41024f82f0c0889072785c18197c36821c6d0fc082e640e4d0a0b8ef0811b436e201e70241c120c0ea104f7864c87784174e01408261c0cec0985082784138308212b7065f03c24190e1962008d0666870e40b0a06f105eb8190c03ca1da904ad87ac40f1a1c410262829a4186a099102c881704398204a10138818cc120a04f7059fc7e04006e0781037a87224167d0bd782da876a417ad093b87888089433890bd78534830d413221d910ee88170407221f41025080284172203d104658241412d706b502624190e3b52095b0301c7ac40d76060303c6413de3682065f06224256e14d20c350e20826443b221dd102e080e443e8204a1005082e4407a208cb04ad8241211cf059904b98296e1962008502588296a033f02f9032f4180e3c020a690e20830d413221d9102e080e4409420b91030142f2e05f201d3032f82d6e36e20b5a852dc71043b520a690628826443b2205c101c88128417220ad1035f8780406220a5a8437c0be41706086e852dc2aac14b61a0081e5c0be405a5097384b982a8405421d09047881fc416921da901e582f2c0d7e04a102e0829040622024085e5c2f2c3e9a045b0520828440b821c010250804543422061101888067c14b608e70f004316e14820a1102e08700409420c5a85e5c7804062202410520828440b821c010250868440c220bca81e5c0f2c013a1f4d01888090414820a1102e08700409ee1a11030882aaa0797045b0520828440b821c010250868440c2206bf018883b04079604b504e0813da07970aab0125425ce3de205f30d7882fd407ea1da904b9401ae156201a10460801ac07961bc083a7c7c740e9d068f80ff80afa13470b91042981d2e07221bb103a54007e3c6a001e84b9c25cc3e9a031104d14228e1ce21a1102e08700437820a11041d8228c11810a83854181a3a0aaf1ef10456821d20b5f0f1d038e80c020e470041039186d04193205ae82f9c25340be60829017c82f9c008a084502ab876a40c8505578d7a87d34134709a302ab825aa0be705f30fc280114108a1da9053482f5a0be71c4102f94251e128e093b0027425ae0582023504b5878740aae0a0b051d42e9e14c20ee1032086b8409820ae10005c002c060102138700802841ca20a010610824c4030202130d28406ae1082009100d542b0e04421ae506708190435c204e105614084e1422021305d3417ce0be6084100398100c1b9a05cd0ce680734015e04650ed4825fa015f00af060886c74190209728321c190c07a500af805780f4e3b5203d28057c0794015e0d4101a086d043f02048f0ed48277a091f096d028880b32015f0899054883b340d7e03110057401ce163a1dcd0ed4825ca075f01e10f4880c9208071da9020142b0e0fd21bad007082b0a0ed704a107a0817043e8209910060831440ed603ae8201c100c0f9a1bcd04b9c25cc07a5097f84bf801ca080704030416804743c0a0e39001687f34091e089304cf8741207d708410d188778402820ee101f586b843fda0ae10340838b43ec1089384bc81ffc11260b828247c0c44091e0193804c80cdc0005048f8247874141126065f0da08064c0c9f06b50d624064e00f60f1900e986dc400a61ac48247c0404091e0193035780cdc16de094100f0800040932064f0cfc4064e1522070b0d7c8189c0a220bcf020982ac411821a8100c94104e3d42060702094100e080604650032802640802080102298079407ae0f6d04bf40f5e07ae0993019b804e417ad0337811083384066e064102708238401c2080e84c9c264c12fd03d7818e825ca1327086d0e8e8000a08a7010101e980c741eda) (ReplayFast.packedGroup 6 0x6f1019b82e1207ff025901ff40c1e3c0a0e3901838239c3a0a0185012c81bc41876064a84dbc26dc3c0a0e390183874140f3a0259013781c1a060f030703c0829bc15e6026b0e448169a060f01e50277806143882030684dbc262c03ca09b70196801fc04f6094f82dc871e413ce0f44803fc260c00fd09b784208718437c21d3901f08307c136e03a8860fc0bd4183d098b84c5826bc129e0bff8f0080484055a0aad05ff80b6c0b820a4107e08252c06d20721046087d040dbe1f21004d40b6e3c0204a100508026a13171e01021086b640176098b072881c840b821f4100a887c84024202ad05568026e01361a008603c2814180d0bcf8fa686b64179e1ad9005d83944114205c10e008080402a203c1016d4301e3c020c07010f8143c05b603c10dce818443fc2098702e08730438021f41008a86f041c120a1107f0800840dd60ff10d38817e40ce21e148375c1bac157d02db876080b6c05810bcf8f00838043c8a018505e78080c155605c102508031c01a61a1107f0870043e820d910ff0818840b3a0ec0841bc20dc1089030785e78119c06fe030700f7427ce106e1c4480f7c230403de1b908555c207402a20e7101e08188415560b9c8101c080c01a604a102e0839c407820441016086da413e500d38f008031c34021a1107f0870043e820d910ff08034a04d70ba50d62800dc18e106ef83778141a04f7027b013540f7e348203df0047819041e2201d68059c02cc073a06ef0283816dc13b60c170341802ea0d570139027783a12098f0c510dc8804a4056208c0861fc210438c20b510df0874e400721fd9061f80ea20def099102c8829440b821cc10e0080f941b220a11037b8131a05b71e01031080b6c024100c78f00811043d4200c706c8870040c2206aa8063c78040c4200c700904131e13ca00208137c282404de04c681ffc227c0f36087301ff8232a17ef0bf705cd81a7a134f0983037f4119e09420f4102e087d0407820a4100608119a129f094f02834260e0942020107a08260c0b821c010fa082904134d04c78504834c400e205c10e0080e44094208510ece81b44098e05308383c380415e2070684f9c230413e61bf90271407be3e6202b100f783f02098f1e010310804841b3a04c6815fc096410e608588409c7c043a82013b04a08208e0202082300c1817841025003f84c8876443ba205c101c887d0409420b91001f40b6e0b3a02da804dc38041402199d004d421ce0ba203d10439817043e821dd1062880bdc0505042f8700814c40da20931009882804014205c104c8810bc372208c10f9880afa18af08410e3086f843a72075101d44190e10821c6106968239c0c86099d005c833543e72031d0f02824d4180a06c500ce82de411f205b90378871043b520c57013c87cb40af60a47053d8012c36821c6d0cea82e640732076102bb81ad41d89057782a1825dc114e1e11054e82d441a3a0ec5040c815dc3b3206f282bdc7c641e321d2d054887ac41d3a0a5502bd878040cc605950ef28148c1d8a0503035381704138a0e7101148210c088201a105588007c352906a78f0081284382a088f0353809c43d3a1cc10e008359401ca084302208068415621a01000fc007c118106a78e40872240f0206a703994148e3782041500608170407221f41073880994182a0f410291811020cc70d1d033183b140a07072902814148e3c020ec504478140c0e52052302ca8779410861c8100d08281a0a470523068e4140e1f02050300d4415ee14d2089f02bd8284438020a510dc8866a41d8a0ab3040c8108c1e71057b85a886884372a1a5105c18197c03021b410fc0838343ac219d505cc80e643b32074f05c68314436aa02890028815ea18af0979062b81e3c1522025f074e41e3e0202089f012f818cc10560e9d076282ca40f1e1b9505f58197c02b21b410d94876e4043208e900d48237c09b20c3b00008230c176e04ab038041e3e0f1e0ac904d1834720c870e01032187084027208f1025883a140de21c410ed482e5a0c8708410e308190c00ce1be10e9c82f841a720e39051c810e4107200390fec82eec0752054b07ec81b6416a21da9062b82a0c0b1601e504ad86d04173203990df68766404320e5904ea81d8402be08ad034e4057e0d3a010105a880f8402be0beb00f3824bc18d20c0302d48054c16520c4f0d4e811c409920411030d80004044207b90d72833840c8206a10d708138413c202e50e72803840a2e0776830dc12241cd20b61046c8186c11d20069078487b8401d2029904a087a8414c20e7103208170401d60ae901094313e153a1f91062781904098203010d9487d84030e059503738176a189f035503f482984189e0941049f8083c0255092f8080824bc0e72019902bc82d840602049900d3806cc053a05248541c2a443d6205a902088256c36820b9903a88079415061e3104694256e0cbe03e082a5c7cb40ea2058b07f486f64173205190e9687ac40c8206a10da086b840982022101ec80d043a82013b048c825040f02074102a54019e00ce05b50e968727412b606f105348107c1746055e804bc102c012d0ba385d1876a400f60b870f968122c3a0a0b730cfc42e8e0d6a0ac90e8281ece18e21f9103d9401ee14f61b41002082e6409ce08448325c6be40c4e040b07e04157e0abe064b05c387cb417060b848325c29ec3682004105cc8139c0c960b84819fc0cfc368a0ac9064e40cfe0d6a19b504da4282e168a06b505c24139e108204e7050582dba0abf08410ed48157c14f6004b0da0801040f1e089f012f818cc105609a3019f8027c00f609f505d140cfe17c606af05b780784067e094084d1c7804134601d3834a8765416f61ea0803dc027c06a7035304608765417c5055f80f282e1c09160b8305f181b1c0446055e85f1c2d1415921ad4820fc05343b52045b05088316c38020d050528866d4083e013484adc0614130a0a6904ad876a417c6025f003d4256e03ca095b054280e0409660be284adc39b43b52089f04ad82f8e38f203eb835a83d1212b7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5f047082b840c821ae1026083b84060209410cf0824da14bf084102a08350406ae1e8d032081d4414c20a5f03aa42a3e16a20a8f01a5c23841c620ae1032081a8435c204c1075483b840602094100a08332406950c4382da8727418820f990ed48310c15c20b730d7083b8402821de105924310e16a2054106a08047c18861d9885b9c210416a208e1071882b840c8206a10d70813041d520ee101808250402820cc90f9280d2c0d020b730456871743b320bbe81a5c2104091a1b550031c1d440da70f510d544250e10820b5104a1874b400ca19b5035a81ab4009e1b410020871b43b721f8105cc80e643b32045105c6824ec12da08a7051287842127708410e4681a0418ba0d41057086b841dc2093b04a04250e1286009903ec81b4c00c60781049981e9c11c20341032086d04098209e70692424ce34820041032086d0411c2088102a0824cc1a810063851087e040c821b4101a0815041a8201ab0648814fa0da70b5107c0828843f020919032086d0435c21a4101a08146436320a8f82a08350403871d99008fc210408a20b8d062e8047a1287094305b0829a4038506538320874a4126f006906924070e03860c4107c081e0401fe0b25042082d44126e04c10248819040d4208e107f480c6437d21f6d03d387ac43b32095105c68194c391a1b54849bc24dc11321c410547403fe348200ff036942a3e15e60a8f028e87c94024a002e849bc1abc114e093680e1c2d4414421f81048c8190436821ae10260875040a321b1904a0805043b32045105928778408da01c301804250e0ec20b1904a186d0409c21d41038c8018a166f1ef104ba86bc417ea1c41053481bfa039f01cf07c0429fe38c21a4100dc829fc0c8204e107f4826e40d3e045105c680e543a1a1b608609c28841232023f832086b843672051906254073e1082000b034086dc4039e07810510824640c821ae10d9c81464047d000b842080244364a000a80e7c6dc4352201ce837fc7bc40dfe045d060982cdc3de21eb10cfa80d2c04ce08410e3087bc43b6a038307c082e7c13070a21008c82464169a068d032081a8435c21b610d20875c43cc2051901ca81a04042207630db88704207071ba105a080e0c0c821a4105ec8130413061f110547806ec0e2103838470828841fd207e903c080e0c16e20041035086d04112208810f888002a07070841054781a041faa0ca90d7086eb4047d0b9f8e3083e0414420919032086b8434820cf9027c81464173e0d7903a887f541972038281a5c7bc417fe1fb48249c2104348204c1024942ffe34420bfe8231c7c440c820bd885ffc0e7c0846074f85d58227c0e9d0c138f78836a4113e0c130f3a805d43f6a1a21021187ac433ea06ef85d581d3a18270c13047341bfe1cda074684c1c6e841682053e83a3c7bc41522045c8077c6b4401dd0c1381ce82174182500ef8e3c82f2c01de074685e5c017407d607d3078c82f2a135f199d04d78260c0dfe06ef05ff4153e128201e102a74243e05f2090e85fdc39c4342205c10e0086f041422045b04604141e08820b7f0f5041c9e36820a7281efc01743b5203df058d8711403270193039340f7e07be06f1028381c9c18890507804c8141c000503df81ef82fec00ca00990001808841e0206410da08288400820463041480cdc06960f9905c24118e0de20457019b80d2c012f0245004b82e1217f70bfb03788118a01c71e01046086da4108609150f0a4118e1f32046285bfc2dfc3c01046383938118c0082048b0da08038c14f61d2d01854118e108a0b8502318282c1fd20b99028c8190436821ae10260829ec12321d2d055342fee1052072707cc80e7c170a048b050583fa4173206410da08130417f50a0b8505813ec108107278420871840cbe0c2705c182e6c36820c790e3682e643ef20e590273835e41e321d2d054881c9c01c6022f0db081d5c06c21b5107a887f540d02061d004882e9c028201e10ef0811b402de07108117c210438c20101001a83184197204b903a881a340d021b71008b802a403c21de100b781fb40e22041b02f583324045e010384a086a6402050b338e308691435021b690db0869440eae0cc1002a82cca07bf06f1061d801140cbe0b830da082e641f3204e70d82874b40e4d0c3b804c830ec000500ef8032803ba06170041018580f7a0c87064302328219400ca0099000181f640802022103dc83c0419c20641035086d0409c208e1051083fa406320869002083d8401c209b704148667400ae08e7061f4015e00ae031d0137830ee066e0044802bc76a400ad030781838718200af00570f02824d4180a08e702dc830ec1d3a03ff06a0815043882097302a1c150c1f0209338cdc824ca00af005700f2828dc0dae08e701a3c2e1c0b090a37847380afe170e0984836bc239c170e07ff00c2871e4388206d7044f821cc105602bf07a24015e0a0e0337002b82114170a0259051b8316c08b50a37812c828da098f08e7019b81e12057f02bf0373c0b0c014206e702e0839c4132204c70f5040afe38c2003f03688225c37220c51014c839c4335205c10fa88394401a20ab70451428de066e07d704228097c04890507819b83112136f09b70658802343f3a0ccd02588301438721bf10f7a830d4132205c10250802840a0e08e70e2081614170e034b037881f5c0def0905040280b0c0702003e8283c3e740a0e06ff037b426de3c020e0104db833c409e201b50e1080c74027208f1033682334128a0a3700f2809bc1f3a02bf0d8280d1c0d5502bf83ce80afa04df08e7060dc2e1c1d0909b784db82a840542014d049a828e41dea0a41050881704380204a100508214434220d2d047382614170e034b0325c341404b21da90465426de3b5209b68183c00d43dd109b784db80c1c0c9608e7013bc2eec187d064b83258239c0b7206f1061d83a7404ee1c41060d40ffe3e5a1c4104b9c097c04f1064b832582e1c12e603fe81a3c7104068d03ff83ff80ffc38f1064b8325825e411ce094f01a5c1bc40695064b81ff8239c38f2) (ReplayFast.packedGroup 6 0xf81048f82504044a1d5d0017835b205df0bd90eb887c4405de071083b1c21041fd20b99028c8190436821ae10d2082f640682091907c081d8c091a050a8017c0e7c005d0763842081a04370200ac80adc056c0d861d6d035a802b203571f110f08806ac12d902ef871881a8405dd015b80ad81b0c3ad9015b80ad8190411c21dd9051087fa40d120fe905f4829dc06be07810db880a7e3c22091f01ca87ba4053d091f8e308114411360307048f4056e10821a410e94875c43672015b034083d4436e2035f071880d040d421b410f3082e640ec6018e80adc718402b603a700df81d44072a1b610275c2ee406c208e90056406fe10821e8d0e46806fc0a81015b85cc8146436821ae101a08246403560f8083bfc1d440ec6077f00ad80ec211371c6105a881d5c08a21b61044d876620c471da90420871840c4608b90f9c822141aba06c500ce82de411f2094d032f8190c36820f990092871b43f021d6105cc80e6413aa0279079c87cb416a21d99022882e3409d602c90032820040f020f810f7480894022201070ef08784209d704eb0e9682a441f0202250dd08250414c2046305d3413ae09d601e701af811b402820a6103208130406021ba104bb825b4336a1e108311c2104020206230599837340b9a19cd0d9680eb4129a06c30166825b414421f81032086d0404420341009d8000c19d201e101ab80004073e04ed02448108c132205c10728830840b2e1b1d0f58829da0b2f1e8102cb41b0e1f320873044f81b0a0d1f00a106008170438020a4104c883c8437220c510168820ec0d1e08c08361c78040c66082b0361810bc34010b3385998253407bd0b338f00838041be205f10e84825340326019f05c186d0417320f61048781c14344204e7059981c5a09cf033700018139a16670bab0599822dc098605c10215826441b0204230dc880dac089d090f85488243c10dd062380f28188c365a056e8311c188c075a056e8311c188c1b9a056e8311c78040ade1f2d016683e640d860873044f868041056042f821786744186202c303118028406b605c1013f415be129a056e81abc04043a820f0102a7804ea149704ef01ef4072e1b521ec905d4878041c0209af0d14837c4190a1f0502118294438020d910196815720b37047102cd87e320b0709910ec8817040722011505c88160a0b470c890238812dc1e0907c383e182ea438d2068483e1c71e43d920304859dc20a41675059b808083224399204c90180800041e121ee10554833a40b350b23830087e44164507938e2081e4a00370865020081fea0f270793035a873120eb71df9012c81d6c00060221022b819040cca001b0470807940f8605410d108700404d2095d0e5841fee02021a41002081904368209e107808000c0ff501c38d1082eac18860c20857dc040411020f0101bc80004100e04c9057d80c02188704290603c3604180d03ef82348156a126f1c4101ef42dee3c02003b0f5086da403b20b7a81a5c253409160b8682b5c1c040ad6015881efc0f7c0c85075f825083d040b821f4104c8803040a55010b80518197a0a7f1aa5017a86692183f08410e3086f843a7219ad011c80f84183e03a88603c0574016104678f2e83974060100b380598119c180d098b8cd887fc2134f09a704c542f9e3a12008505f34156e1a5a055a8369c0be4372909438e3080404385a0435041a819741aea0ca50252874741d121fcd02e482294014a1a5d052e8097412860f2502348156e35a208e684a1c250c19da055b062081b4c1fd20b99032086d0417b204c101a0875040a7e010b0180802640ebd053f8420832640a7e009100d581c4401320e4100a0414fe0a7e071106a082a443e2106d3836980d2c1932093701f782104009e1b4100208310c0d01093784208123407de004f0da08010408f2093681f7c226415220725012c8251a06970b5101a58194c19220f1104a0875041dc21b410d7080e640ec20ae102a0874b416c21d988329c2104060204c10248822040c8206a10da08006411c20d45053080dc40082094100a08018c091a1c8d0048806ac0ea207110f588194a00c70841026c81a04044a00628369c2d44013207d903698190411c21fb9053080c640a820d4100d58324407de0301044086d04008201c281f7c21041c8202a90d18869840d020b7103aa81a840ea203710112813620da708410d20813043ae206d3018080fbc0d02053f02d140fbe10820b510e46806ac171a03410da080e643b3106d3864c832441e220541071880d0415c206a10da086b841d5203990770869840da6041d069241b4e10820b510340876640da6045081a5c210408a20b8d0e4680d2c0c820a6104a083c44044a0301026c80fbc0921034b84208690409821ee5034080c0406960c5d00e54156e0ab60899054881c940db20a4a8329c11b413d10a4b86208251e14d20f99012f42a3e14be094082adc156c34820b710020819040d421b41047083fa414c21f6d074c822040a820d41054780c041d021e410eba8698436aa0751023682c920ab7055b0432801940fb2094700858292c16a2065302a08350406ae011f032080c643b31065383298238214970841024682c941ea21b7103a88350411c20641026087b9409f20301052586d5202170fe90dec82e640c8206a10da0813041d5203410ea080c040a820d4101ab8790436e21aa90d304251e19320841062181a04128e0d410547c68c416490947847082b840c821ae1027c82d641dc20b250ef08698414be1fd50fcc4310e05520d410470819043ae205a38592877841ea2021102d14156e3c020e0100278156c36821d61010c811e433aa0b9901cc8310c128e0a69012c831041f320a8f064c87364114e093702a280aa41a820ae10d7083b84128201410e74875940e0205e90f2a81474021600510d0083144132206c702e082b040fca00a107ac80b0c12c50937842081a04126e054106a087a34346208f6849bc238415c206410d7082d641dc2094100a0877840eaa0751052fc1a343f310a8f842082a3c0d02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e7043a4249e124e0a210021830aa124f0f8103c082e041a02093304938124a0aaf02c305ee802840b820991062886e440852025103c5424ee3b52093a81afc0d7c34621b710180878443742096c849dc7bc414fe1ddd045dc1ad410e90a3f84208718412ae1b4105cc87de41cb20f6101d3835e4147e1b6101ca831840ea2068d034086dc406be08e10718819040d4208ba853fc31040d85095781a0822040047084102a08008c06bd0c4b86258255c14fe093b0cee876a40aad093b8ed4824ec047d0a7f8f78816d414fe0a73060986d0411020467036c8777208cf08410f788119c1f020a8b03c04312e04420f01032086d041fd2004107b08312a0aaf1ef102ab816d40f6a06d9053f829cc1f6a1ddd060986d0411020af282abc155c047f1ef1053f829cc18261b41019480d0411021f010f8680f741e02023f00a1811640c560669079087004180201cf0161821d40e72069b0fda4073e3de201ce80a1c7bc4028601cf80e78777215170a8b043a4050e3de2014302038117408160077031986d6404021cc10e00868841bba08a10d28821d402021ef1017581a7c33520739073487ed4000202610603830820d3f01010f7882d840cd2069f043c82ce40bba06a10d708186410d21ec505bf8679411b201690380800043d620489026b867d216ff08410034823a43cca1ea8803bc7bc410ea0077017582dfc0e720669034f821e4167205dd035086b840c3208690f6286794021502eb8f8c8032405d6035e8085c01a411d20c6d0f54401de108201010f78801dc08ba010b075c805a40002063b0fa4819a40d3e0879059c817740d421ae1030c821a41d320a8d06bc8300c3f6a0727034087aa436e21f51061781c420e4f068d063687f5202171ef105b081ce416ff1fb50601c3b741805023f8e8c808fc051901438f78802ec1ca208a102e0870041ce2020107908050c0c66045d0f508110410ea0b7f003b83ed2127706610cee829cc3682088102d742fde17ee093b05e482e4a17ef0d8902c4800bc0fb20bf70085867740e4d0b9385c9816cc01fe0c0f0cee82f1a181f002f0607829cc3682010a82d9c04040eda0b6d01ae80db43ada00ed02d981f640d5a0a7f05398304c36820f8101a083de43a82014104a08002c151e05190d7080a340cd2018d0fcc4002e0d3e08790d9c82ce40c8206a107f482fa43a32020d04208002c04ae093f013181a0414be0091011d4095e031a08d48005c20643f310b938080825e41276076d0f9a81d7436da0b6d01ae80db4172607d902d942e4e0b66094d05c98002c0d3e1b39059c819040d420fe906a28298406e2086902ea8050412820257005687e640e72006906368018a00170a8f07f482e640a3206410da086b8416b21d4101468250404ae0669000587e62151f0841062581144171a1b39059c83d440c8206a10340829840baa0a8e85c9c718434820b7100dc819040d4204e107f4829840baa09b904a081a7c1726045101ca86d84169a1f988005c1ce4015905b38534831040b65093b807f82534178f0bf70017c29a4005d0bf7808082fdc1cea01410530875040c821b410d2086ce417320c4a807fc11940fb2002f862081efa060f1c61008087bc43d4a0da502d2803d413ba0ea5043687a24005a0dc90216807743dba1f750ed482534060e1fad06208013e0db20a6903614269e333a09a6834dc3b740d350307802e80c1a0b7706dd0ce086b7415b903078534831043882030707f482e640a3206410da086b84348204c101a08246415e60fad02dd874b400ca004e82ddc16ec1f0207810352800bc0f4d030785a880c1c34820641051080c643b320451007f874b400ca0bc6807fc3e040f0200ff004c824ca060f030705a8874b400ca06b50cda81abc1856004f00a086d043bc21c6d0edc80e643b32045105c683d4412761e1104b640c1e10820b51018383d440d02000b0ecc82e34037e068d0f5882a440d4a077505ff82a920e9f04230d1081d3a0017031901cc86c640c821b410d708130406820919000583e02060f0b51022887664063202dd0d8c819040d421ae10f308246438220f8103c0866e436e2049283dfc04040f7e0e75033a869b439ba0fcd03e6816b40b121a750de680f24335a1dad05e68337409ba08dd032f829841d421d41077082e0c0c8206a10da086b8434820bd903ea86ce401ba1e190d508798417aa1f8105cc82b84074e03070ed4871040d860ead007681dfc1f02078103d383c643d62055307a880e54035d077f8e96866d40efe053302a083d440355065f8d308198435590b8385308190434820b8683dfc1efc06721bc90fae82f240ade094d05c18197c184e1b41063c871b43f021d61010c8675417321f79072c83d8438820d79044d8020c09cd089b82828139c01321f19078c874b4152208410e308226c1ea20395034086d8406c20bb90014821043ea20091020e82e9c02821de100f08194a113708410e3081d5c11360751001a812e4045e1b550591812343d1a08c9027b837620f7f1e0102d982f941f1207890ec480fe41b121e3900c4830340ade094d00c9c76a438820f69073882e440b8203910ec88064c18a21c5103df8243c0cc905b38700816cc105a0025057882474023a01cd0f02838e40ade00f70e82803b4126d00f7812c80f7c3c521da907e883e6401ed05b382d9824e402720f5d031c828e438720a1b060f8315c0cc2054700514286e3e5a0fd9012c876a40d8505b38e208056e02b60085025887b34180a0c2d01f9826443b221dd102e080e443e8204a1005082e4407a2056f01ef803b4120a1da902d94056e02020623005a87cd40eba073507b686d7416ba1b350db682db406ba094d0ed48056c3e5a06c3050d4056e10821c6100ad802643a5a1eb1054881b0c3ada0763017780a7c0c821a410e9486ce40d0203a7027586d84072a07510e4682ed4035200ac8275c13ac38c1029f8eec828843fd2068905f480a7c0f0102ef842087184091a0f510db8811440ea2089b063080bbc0c820a2103448298417d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101010880cfc02c603af0644813240d96082482dfc3804153a05bf002880b1c104a1a2d04478222c391203a503f780dea004702210780833840c821b41027082384008200e105c38008c170905f382f980ea4354a02ed02dc83bc4074607d282f9c17cc1f3a085d05f380e74179e00b281d1c36a407460605052b8061207471da901d183a14130a0ef100278187c14d203ee81d1c34b411cd074f842087bc4057a1cbd039682c743b9a093d05d680f340e9e0da901d18166414ad03a38d7687b24175208ed0e76829a404b20423040581d7c3ba21f4101e8818cc17a5074f8ed48156c35da09430534871043e5a074e80bdc1bc4129a034b032182f7416090bf78d2c82e0a134f0ead05d482e0a07bf1ef10fba825d414ea03df0f3a41eee0682088103dd4250e02021ef101ef870b4197a04a5025e87474117a0e890fe681724114a097504a183e74134d0943837882534128503df8f7882e4c07be1dcd00e680fd417ee084481efc7bc407be1c0507c680214079a1ecd061686fd4129a017a81efc7bc407be0bad01d681fd417ee1c4481efc29a407be1da9042087bc4074600bd0396878f41c7a1f3d031e82c74071207c9049e83cf40e7a1b3d059e80dcc0b6a19dd0032868f40ea6074f853f873b20ea701010cda81ad4067a08e1071880d0415c20641035086d0435c205d90110803743f020ee100a0825043c2201e103a9825b206e70373036c829fa06e71ced0076868f40202033d01b9823841c6203410570819040d421b410d7087104188203590110803743f021f29077081e04028209410f0880784000205e1024c81b540e0208ed0e92811c4024a0a3d03a7808f207471ef101d18056c17ea0d3d04c48312a02b7015b029e80174005d015b85fb8056c011205928263c2f741bf1059387648164a02b70d8905e482e0a07471ef10d9680e8c35e103df8f0087bc4113207dd004c80f7c3f120309039686bc400ba1c4106208056c3f0903df8f7880f7c3a7a1d890de4834f400ba1c4106208056c0a7903df8f0087bc407be04c707c481e2407120d8904c483104032504c78f788131c127a0c4b809e87724189504c784208131c3c7a0e3d031e81f24347a01010e208310415221eb10388828f4047a08e105708190435c20221077082504028201e100008688409120499018b823b4073e06ef02114131e17060bf7076440f7e3c021ef10e7886924163a0f6d01ef82fd217971ef1037880fd2172706f1054f4312e38820a69062542e0e0fa602ed05c18197c17261eac85c1c2e0c0cbf02f50f5642e0e1706065e83e9c1f4c15da005d05e582cd20fa70a6902c9c164c129a0c4103e94164e129a059301ef8131c0d5f1f2d05c24164e00ba0c4101f74067e3de206390cd6868e41776094d00cf41d9e3d0206ce80cfc0f84033e09ff8da082e640732005d061f4197e02020e75033a8197a0f271ef10e1e82dd4187a043d03c98310438820a6902ad816e417521ec9013c8155c1e7107938369801740ab6079302dc4131e05ea056e8549c7bc415261f2d062542f4e05860bd28409c7bc40ab61e74856fc2a8405420a3903f882d24388a0a6902ad8310434a2098505fd82904142202f50311803be0b821c0106d482ea4094200a104288232c1a0907d387cc8190a0b3f059f050041cae3c02030902ad83bc209171e010d248156c1d0909a786208269a179702f5001742f4e17ba0bd3029841e4e005e1b9480c9c064c011103a385fb87e1202f70a6901efc7104188203de82adc16643c021ef1002e829a408d2055b05f283e240f121b8903d282e2407120bf90ec480fe41b121e3902c48262403121e89060683a240e92094d00bd877e404b20791018880e8a02f7017b03c940fbe07de058e852bc34b40be5058f874283bc438f21aa50376816e407520f25057686bb4030a00ed02c783e74134d058f8ed48163c01320a910f5882a14350a1c41052b836a4179607ff041e8122a14af064303e18108c132205c107288257e029201c282c7c163c12be094f80328000c044207b90780833840c8206a10da08138411c20a2104488010401c207ff04a7871940a8207d7052b87c441932072a84afc0fac3882095f06d482d1c0fa5095f832181f0c12be042282c7c20a40b1e0da9007781ffc0917048b056f41f4e0fa6044304094163e0c8607c30e208227c0846080b04c8816443b2205c10e6080e44022a1c150fd483ea433821bc103b8839440292027101f282e440b1e000307808110c098d058f82c78668407d609ff07a241b2e0002048903654058e02c6076702c980c02075f0c11023880ebc02c509ff8447827fc15ea06af00f281ffc16f60687002086a140fee0a848357c131c0d5e05270d428070c16f600e307f882ad406d2025105d583dc418420923070a800f4158e05ba8293c210418220471029383504091a08e107188311c0c8206a103db875c43cc2021101d7427fe3c020051044580e94192a09ff0d0080e143fba0e79033c82b7435820d29019883f743e3a08bf0532812ea118f0881060e803343e020517046340c1e060e19a4818bc1284040205c10e0082904062d02d386da80b4a0d9f0fd106c08308403021a510367802aa18971ef10eda8312c1275055782ab824ca1277093b04ab816bc188208410e3087bc4124e074703618777404ce0f8104c18099c173d07478f7881d1c1cda038304a3877720707026701c14249e3de206c30eee8249c147e1a41002081904368208e10eec828841102035e84abc7bc412ae1fb482d7c7bc40b5e1bdd0260822043bba06410da083fa400820f6101d3811640d8509578f788310412ae07dd012f8155c3bba0b3703974097e3de209330eee81bfc0e5d095784ab878a43de209330dee8777212670bdd001f821cc113e0c510dc88225c08520251073881704050509578f788255c12661ddd05ee821cc113e025f031981b4412e2009e84abc7bc40aae1ddd0499c24cc14421f81032086d04348209568499c7bc41f02078104998255c0f4e1b410470819040982) (ReplayFast.packedGroup 6 0x72b8f0087bc4109a09390d7883a9400ba055b05f381cac0b1e0c8480bdc05ec02720a7e80bdc78041c021ef100bd836a411ce08730245829fc19e204f100da83db417ea086d0e8e819b4128a034b04a682ea4160a1b050419804cc0846025b0314826440b2201e502e0873040f6219c10de0839440292095504a480644008a0655061d8310c172a0255054881f5c123608ff01e5814cc11c2064102608058c10ee0b8f04604058e020201630163811c4099204250000812dc0912008a8163c0b1c0a290c438d108310c34a20a33061040f2e34820041032086d0411c203cb053b82e540946042480bdc7bc414fe0f6d05fa821b43a3a055b02458250c3e5a017b0d82429fe00ba0a7e854fc2a7c1025048b802e8122c14ff1e010f78829fc0672004907e482ef41a121bc905e480f243b920dc902e48752404920bf106a482534101605990d6880c440765080b80e48163c0de2034b028287f2417ba080b00f282e1c09661a41002080d140d2e06410da08115c11c209e105308220400060ec903df82af400520b2300fd82ca415921b2903fd81c043ec204890fb28166a10170e0100148202c02660b23016182a7415920a1f004c87c641e320697054887ac4059e1f8d0251839440f4205c10e60817441ce20a090ee08264415b20dc10dc883144335202890764868840b3e0d290d2886b0404d20809044480a64077a0a0100e08736402120ce907e8876f41ed206c904af82aa4033e1b4104408290c15f5019f84208718438da0a190eb080864173208c90fa883764091a0f510f54836f417720d9884afc21041d420ee1035086b8401ba1aa10570823240e220ca906ec4128e0946099102e08257a143f0ec9019b8000c143e0ae900cf82ca405a606730da0811c400820407047082b840c821ae10260818c406b21f29028b81f2a143f0e010d288287c1ca207a102e0873040ba21dc104c882b641b821b9102cf834a4358202690d988158c14020ce90498807020b3f0e0102de80e140b3d0a1f8251826440b221d9102e0873040722011500a483824032203e505c88287c038609e50e288262a143f010101a28785416520f6903398182409920a1e80cfc688406890a7f82ad829fc3de20f5d0d1c808e407520be700cf429fe152605ad04d682f9c134d0a938f7882a4c1a7a19bd03768163c14fe02cc82c7c2ea43e5a09428549c7bc415261aa50f3a82f9c0b1d0a938f7882a4c0aae089f0fd687dd41752053e8549c2a4c170606a50f6481b0c060d0b8385f381f0c17050a938f7887dd412ea013d0fda82f9c3bba017505494227e3d72089f062080494135e0b8385c18250c16771f2d0676426be17520ced0eb6826bc1676094d00114227e3de20975009e8777418820a9306d48227c084601330347826bc1676099102c8876440b821cc101c886f743e5a011503d88670437820e5100a4838241292019100f880f94172208bb0f78815cc3d6206ff0587867d20ae71e010f78815cc017e0b7b022087a840a0e045d0cfa81b241f6a087502388160c118206090de2879c4076a1a5104e780d8a0b070ff10d228160c13ea072282b9c15cc3c020c5504ca86804002a06470eca8230404a200268323c7bc40c8e0fb482b9c78041ed2091502b987b043c6a1a350700826ac11820ab10de28095434a209cf01b1812043562010904b380d3a13570ff104d587854104200c3061087c74188506478f0087bc40d920c5504ca8680413ea0ac1000a821d40c8e1a450db4867d408e2072302ef811720e470841008082ca40e46067303dd81a0436820b810eb082754119209bd0f744191e1182060901288191c15ba01bd01fd4269e035a09a7017642f9e12f2025905f383f340b121dad053f42f9e3de20be70f5e87424366a08a5056f81fd217cf1e010f7882f9c1f1207890dc4836243c720989074487a141882094d038d81bc40eb6034b026342f9e3de20be70d78829fa17cf0c410361878041c021a2906f8817c40e6a0939025283bc417ce0829040181e74039606230fc24200e129a034b0f8282f741006042304c8816440b821cc10e0a86f0404e203e50447821aa1007080300998108c1322059105288170439821c010de08394412920d3102df81c5c17e60827056241c5e0e2e0a91038281d9c116d0827841381c14116e05a3045581b3c000603370fc2422ae11560e49023941b3e3caa1ab1038081b3c3e520f050fc286b8415c20a768413c04040fae0b290001819cc099205a30413416fe1c52062904554200e03ca0b8702598690400820705032086d04152209e107808000c0846099102c8876440b821cc101c8870543782027101f282e443d4200e9044781854158a0b2904018231a06971ec901a58250a1157042304c8816440b821cc105188705437820e5104a4809c407ca08ab038282a4408ae000302df82e1c3482064104f082984111e0615049180ebc0e01088f8fc880144111e088a82dfc246c17e60923033980ebe16520ac48491c11c40b461f8507828248c36d204808455c6884115509a787e68269a033f0ebd07ae830e4033d00bf8f7882ea402ea1fb5009281d7c017d019f80cf80e5e17520fd8857dc04041e020379057d800041e32039684d3c7bc40b5a09a7053a402fe017e04228183c7eb40a7f1f2d029f80c1a0ae71e010d00815cc35290b8380cf82e0a0e1f06bd03a74177e3de219f50d10876d434a20a7706088222411c20e31032081a840c621d710008879841d520b21010880c84064a1f5503b286af2004707c30534871043b52075f00998202c0846099102c8876440b821cc101c881ec4382a1bc10728805241292027101f282e44004605df00e181c3a0047010100118000c170a03af02df80414344201c3062182094368a0c21053b8098411660ae1000083274067e1ae10fa4811c405cd05bf8736809540b7d03af80f282e1c157a0b7b02838690403f608250da280cfc193a06410064811c4105d05bf847f8246c07961b410020814cc11c20e31032081a8409821d710f30816fc193a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x236826dc136c18f9043f8f00831f4087e04cb01dd8129c07860c2101bb83744092e0d9d0f3880d0c0f621bc106d0802ac09a503bb8f00838040776038f019d80c8c051e0a01022f8368436621a01020481924088e042701654132e09960c7c821fc10fc05be04a70267817040656082101c54133e099e0c7c816fc31f41c92038b02e0839f413220c51010482f440cf903db81ed8035a07170e0101c5831f2087f1e010700810fc071e0a01009881cc4366202df0145817040942032b0d0083fc40c92046a8145c0a2c18f9043f821f831f2068705c1050480d0c1fa206b1014b40cae1c0200a1051886f04140200ab019540f6e3c0203db063e40c0e0afa029a824bc31f41d621bb1024b869f205371e010700831f40536030906f8817c43a120145046080aac06061bc10790814c40b821c01053e8264411420c51061086ec434f9029b84be8035e3c0200d7063e4125e1c020a7d00be81704398200a10f3e8125a046f05d1073e814c419ca067c8143c3fc40fe21bf105f880fc4050e0237014d81b440a62047f0f008380433e20971022f800c406960c5104c88164414a205c10e60870041ca21df10698805da06970dd105e880d2c0786044f0dc8411fe3c020e010d00837c40be201450181811fc37ca02f30d3e839440b820a7c823fc11fc18f9045f8f00867c4026202968235c78041c02046b063e4111e088e0dd101a586e4408be044f8227831f20697099105288170438020e51050880a4a052f0e01014b82802084f0427063e4103e1c02040f063e40a1e3c020e010e78833c409e21c210478812c4050d028f8147831f2077703bb063e40e3e071e0c7c80e3c09f40ed1036f8d9080dbc06d7036b063e40ade056e0c7c8143c0aac1161033b819d831f2065f032f063e40c8e06460c7c8149c0a4c18f902f38179831f2052f0297063e40aae046e1b21015dc0aec18f9023782e8808dc07a202ab0143405de1c020177063e40a6e05360c7c8143c0a1c18f9055b808082d440ab501e385708078c02dd01db84208076c108201c70e3e42f2e00da044080c1c060c38f9016f80b7871f20ab719e904a8402ae01560c7c84a1c3c04000608e781a0822043a82004786a081504008e1c7c8009c004c38f908738f78821cc17ca03890ec480fe413121e8907448239a10e70e010f78821cc1b9a1c21058e80c7417ea086d0e8e8239a10e71ef10439820b4123a1dcd00e6878141c0a0e390de680fd40c0a002d0d0287f341286055b00c24250e0b321da90534831043882094304bc82f2c129a034b0cfc82f740c8607b303af818cc0e16052b0f508110401d21ac505648081c08ae0b290001807ec13961e0105388076436d21ac50d0082ca4118e09f5030b86d04372202190cd487d440c260c9102a080eac17bd01fb85c382af434820b710020819040d421b4104f082b94183a084500fd86c043652056a8295c39c4172205c101c886f043b22052a8103c6be4040e1ac50067829c408e2084506088048c14ee0b87000d820ba02471c6104708048c0c8206c9023e86ce400761b61014282fea105f0b87055e8690403f606410064820ba0e17070b054886be4040e00cf80678104c36420bfa84a1c7414175200ed04a18292c00821b4107808000c106d08738439836a417a6088503c942f4e17a60fbd03e48121a17a708410f7882f4c0f7a1bbd0d9686f241a7a03ad0f668295c0b321a5905d480b3414d202590ed48310415250a5783768344414ad0bd385e987bc40e1e1a39011c830e411cd070f8f7881c3c09161c2d047386fd209171ef1024581fd43b920a9e8245c122c13e605f304d3815bc1a0a072a82b7c1cac114a1da902b74269e3b5209a70792833b434b20be682f9c2ea40ab609850792831040be5070f8f5283724085a0a9e8439c71843de20873038782694034a1ea5035e866f41b92042d0fba82fdc3f5a072b029f86a920e1f070f0d3a82f4a0e1f070f03c9c7d74180a07928387c1c3c379203ad0f6682a7a0e1f1ef1038781fd437ea1dc90d1c82fdc3bba072b0f7880f7c0e9f1f2d0f3a41c3e1082070f0e5e81f24079a074f053f834440b1e1aec853fc29fc39d9070f83878122e0b9208e68387c718411ce02a50e16822943b52070f068883c940b1e0a7f0676421ce3de2072d0d968221435e20ea502528239e3b5209a6853fc7bc417ee07c90de487d7407921dc906e4817243b520a7e8243c1af41882074e84f9c21f413e50a9f8620876a40e1d09f38ed4827ca0e571da9039542f4e135a1da905e941e4e3b52079285fbc76a43de2079305fb82a7c3d4a0bad01d68121a17ef09ad05e941e4e126a07928243c6cd4147208a502b781fd217a71ef106d6816b414ea01ad04d3c27cc1f9a07cd02c480f24335a1dad05e681c3c1a2209a684f9c780413e6007d00c483034153d09f384f9870141962008d0042812c4185a1c3905e98156c0b090bd382cc829a417a60da905d487b24120a0405012c87ef413221dd102e087d04094200a101e8818cc090d0bd384a18079438820c41070c826443ba205c10fa081284014203d105e987cb412090bd385e9810140de2034a84f9c780414fe03090e8482a7a14ff0a7f05e2823c4366a0a3902b78341401da055b04c282ea4128604ef002086d041e02000304f9415be0ab6098505f386964128606f102b7871120e570d110387429fe3c020a7f0d2482a7e1882070e853fc310414fd070f838782a7a14ff1c41053f4269e14d209a685f3c29a417cd0a7f8534829fa153f0d2d054f41c3e1f7a0389038742a7e14d21ef1054f83734027207cd05fa821b40ab60e8503788163c0e56017b836c86c12153f08410f7882a7c0f7a1bbd0d96876241a7a19bd02ad81bb40b1e02cd036c829fa153f01010f7882a7c01ea1f7502ad86a940de2017a854fc7bc4153e0fcd02c4866b414ea01ad02ad8269e05da09a705fb82f9a153f0a9f00bdc71040e550a9f854f81bc405f2055b03c241cae3de2072b00bd82fe43c7209890f448156c3d0a058f002e82f9c3bf1) (ReplayFast.packedGroup 6 0xc7c847dc23ec372103bf81df831f2065f0251021480bea0f4f01e303d34265e38fa010103ef802d43e6a0f35039a86cd40e020a690d4481a8400221c4104cb83fc4065d099784cb831f2065f1c4101978280c00420a110e008294437221f9504bd8068a0fbf1e010700826cc1be21d35049c874241d4a04a501a4829a40fbe0ff104fd8008419820a110e608700402aa061105288710437221f9500e3427ee13f60c7c84f7c23ec18a107df83ef8008414820a1102e0870041f520a510e20827bc18f907df8444807fc3ee2082105e886a043f0a0f05017c830441a8208e10718819040d421d710f30823ec0fbe0211062887c14064a02590ef08321438d201e280ffc2304378205c1052083f043882014b00ff40bee05f6022684d9c3df414d209b30481827ac13a609d7063e4278e3c02023501b48239c13c509d384e98205c0d7d09d384e9831f21207090304dd8270c11821bc102e080f0414820e7d04c880b041f82073f0e88826fa13870c7d04e18239c1f8202c10660828443f2a02ba84e1c270c18f909bf84df831f2136709b30143c1284040205c10e0082904050e00208479c22840182094a8489c0f040c2208e702e08700437820e5105088252a102f04a1040b80802120708210fb882f441d82096f047341cfe18fa0c2100ff80cc4174a067d061a4205e0b821c01052082284102d02bb8e608700411fa0a51061a80aec0e7d08e781e0818440b821c01072882844102f00bb07e0425ee14d2097b015b81afa065f032f040b425ee12f60c7c8113c089c18f902b381598239a12df096f063e41cfe1062067c847dc264414a205c10e0086f041ca20a1107e08252e12960c7c8317c74440c5d08a78453871f20c5f062f03ef4059e02ce1c7c80efc040415c201df00b7418be0c5e0768800bc3e1408e21ad4840bc07fc1f8102938420871840202094301498011c368200410ea28758408f219d505cc83d84073209d500ea81d84102e00170f6a823ec39aa073f0faa81b1416f208f902dc81c04165209030489823ca11f70101000082c040e020471047d4005e108200170e3e4244e1dc205370d708244c15c202ae8489c210412261c7c840bc71f40202081703718210402020261047586e540a6e0141040881ebc34d205010380813041652064104888006411c20d4104f4832a439520ee900db8310411de0c810d6a803f414d20ec90fbe83df4108d08eb8475871f2102f08410e3080404102e073f0faa822e419aa1f3900bf8032a11e708410479871f21207010100a08250403c21a6903aa82d8412060586847dc210438c20101000082c040e02076500b7823ea11df08ef0e3e4032e102e1f55006581cfe0a6e073f00a08238400de07ae840bc718402020b5100008205c1602070103b2805bc0e6d0817840b871f2008f022106708190409c208e1053080384008d071f838f81df2108f084703e7822fc18fa08db02e08128401420f590de083944029207e706108164414a21dd10e60870043e821a4d042a80f941a620a1101e88694410ce1d7d070080df40586085704f286f9434e208af07e88242414020215005880a0402e50857870087bc43bca0fd106f280a0414021b7d0672806c416fa1c80846dc08a41412019505208264434a20c510dc886f9413ca1de5046d8215c1c020c7d046b80df20a6f0a6107708190435c204c10570814da0f5f07af0e3e422fe117e0c7c80ffc07fc18f900d7806b80c0a0fcf07e7063e40aee174a1b908225c0f44089602ba817bc0bdc18f9084b8425825f4084d07eb8299838c40fd601e28213c109c18a2099102c8829443ba205c10e60870043e8200a10e0a809c4142203d10441876a408b5088384418221c3b521d7d021d8199a084f1e010700876a4084e0cf102788285411e2087f0431831f2084f1e0102138116c10f6085e8213c7804084e086b021d8183c0ccf1e01033387804053605c10738800ec0f3200d7036d40a6e3c0204a1008a868043c2a0799014d410ee3c0202b1015b810ea084f1e010dd886f9410a6003b048a81e64084e02b70ebe86802084f1e010700831f411820bc107908030439821c010fa081f1411420f410f0a830843402042706c0837c40be202fe8423c211c18f902838141831f210bf1e010e848217c08b507cf83e7831f210971e0107008212c34920a15047881f8c107e08430429c214c18f907e383f1820fa10971e01042580c243a1207f3063e4212e10961da907b48065c08b5084b87008212c18f9083f841f831f21077083b063e41c7e3d920d7c83bdc1dec0e3d078b83c5831f202e71e010700805cc18f9018b80c582782063f031f063e4052e02960c7c83cdc1e6c18f907db83ed871f20fbf07df063e412fe04420f01067081904368204e104708010401c205378420814dc38f9076f83b7871f20e3f071f0e3e4035e01ae1e008143c2284017506938250808041e8205c10e0087d041ce20a41045080304088200bb034940abe055e1c7c81b7c2a441c8904f38f008128409e61a00832dc196c18f9062f8317802ee01760c7c82f5c17ac38f9058782c38250a01af07990dcc8035c056e1a008149c27843e5202e1032086b8409c204c1057081b84008d01b783c0806dc1285053b8420814ec38f9000f804a83f4208670ba906be413ce3c0204f3063e4116e08b60c7c8089c778403c503038f008380418fa03030f14838a40c5219d106188044c086602c3005087c2418021f2102e08730438021f4102e8839c407820a4104c8830a41e4207210dc8831440512000f03f880a4a001f1e010e3e8003c18f903038f0080a6c1e920a4901f881d240605029b863e80a6c06de0287025f80aaa050f1e010700837c40be21d0901a4867c4050e03030d90808ac06d5036f8f008380418fa0aa10155837c40be203490cf880a1c06de0302814dc78043a92024905f883524053502ab8f0080aac0da20531021f82cc4050e03db0d9080adc3402044902a48212407f60431023d808dc0b820a31026d872c2046f0c7d04c8831441062)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x841078080f9c097d03bf81df805ac1f8208e700f542d7e028e094084c7c263c18f904df8700831f409be0b5f007e82fba16bf1e01070087084096208cd05af86f041782065b02e0873041ce20a4103e287a840cae1e1485afc230416be0657832b831f2076f0a4105088170438021bc10d0880eda0edf1d0101904059e114e01b68507c283c38f90b6785b38000a164f0f85037e80912028f01470e3e40ace0f0e02b2809bc1a04026e1b710ef08078c1a810b9b85cd871f20307037d05ee81df216d707a705b5820a403061b41002087e040f020f810593871f402ce070103b78062a164f1c7d049282c9c06010b6b8e7e82dac05660c4485b5c15f43b520b6a8111c088c18f90b6b8fbe82dac160e097d007d80ace05f201830159806dc03c60aae85b5c2dac0306077b0da087e040f020f8105938299a16d702f90d7e4233e119e1c7c83d3c1bc403061b410020876e43f0204790cea82e640f020f8103d382dac1082048d051281d5c0ea21b550dd082064109e0a668019c00cc38f907878e3e8326414d21c7d03c38322416ca1cc903b283b540f020a210fc0819043682022101a08750405c60233037882c0a05c702e303ed82d2a05c70b4b0581820a4160e1da90f008380405c60a17042687e24090a008503ef83bc205c71e010024801341c0a05090ffa87f2403921f8d030080b8c078e062e850bc285c05f200fd0044873f41366078483c3c1e1c0f2e0a0305a5818fc160f077d0dc6835f20c7f063f058381c0438fa051f03c0866e435fa02f500ed4147e0a3e063f817a86bf214071ef1050182d9c0c7e0b41002f81c043caa02fd05a786a440f020119035081a44020206fb058b42d3e02020b4f057b817ea162f0b170580807cc169d0b17808087bc4000205fb0d4881e04023206a1034882c5c05f9063f808083e04144201190fc0819040d421b410d208043439ea0cf9027c870640d220bd502f287c043a8207010f2a82d2c0a3e0829031f8016c00020a2b02fd418fe020219a90d868000404c2050103bc873a409aa063f042081a0418fa1f7d07be803f416a60d0101538718436f2038d059482bf407021a2102b3831f216cf022105b3829aa0bf708410080817ec1f020a21008c87e040c8206a10da0869040c62035903ea873d43ab202210d508179406820681000087bc405fa0841028082d5c10820b630e3e417ee10821c7d008087bc4168208190340829ac348200410000819043682026105108298417d205b103c0834040e82087503bc804ec39d208290378817ea07e703f3063e417ee1efa1f7d007e825f40afa1da902fd83d54100e0889001080a1c14820a1102e0870040f461a110e20835f439fa1d7d03a1833f20bf71a4502fd831f20f4707a3063e42d3e02021b0d008082d3c108205cf0e3e41e5e0f2e0b4a8501c6ce41ec209b9032086d0409c20a210440806e414050b4b8f7880bf20f2f0841008081e5c1696048d0d4881e04144201190fc0819040d421b4105ec808840d2203410f8081c04095e0a9a85a5c040416960b430e6a82bbc111a0aa3057f81c041a020b0102f081e04144201190fc081c640c8206a10da0813840c6207d501108786400221aa1035482f543a820157058c82c8401b61de105898156c15ad0b4385a181404010e010103b982b2c025e19e9017c8241c108203f70e3e41e5e160e079700a7412be095e1c7c8305c1bc4168d00878e3086d84010e1b39059c83d8413720501032081a84368204e10510829840baa088100dc81e040c160f8085a5c718436f20aef0043870340a020b4b056582d8216970b4b007983a440c6e05b102f280de40c8206a10da08130438320119053182cbc0f010aef8577871f2029f084100a7871f2165f0f8105338235201b705e9006d824420f0f078703c08288402321f81032081a84368202210348817943e0207010e20815f4165e051f0414876a43c020b1f002483f241c0a05090ffa825ba163f0b1f050b81cec11e2099704fb41cee0202073b028080004091202fb07f88294a0e77090100ab81cec1fea0e910144827ba0e77004504cb8250c0f090b138e3e8718416a20501072082c4c0e760d6084b7c3b2405ea1de100e48240402ae076907fa80984100e08e70144825ba16271c7d0080814041c820001019082c04164107878e3e87bc435220d0103a080bf40afa0f7d007e825f40f0e0b130fbe82b3c3b520a538e7e8294c11f50acf8ed4833f437ca09ee8589c6bd4174a0c71028a826d4132e0b12807dc265c0f09078784148229a15af0ad70e3e42c1e160e1c7c8581c2c0c38f90aff857f871f215970acb0e3e4182e14ce060a8529c66a414a60787027e803ea154708410551871f201f700fb043282b3c152d0a6383c08298c1f010a978e3e80404152e0ae7033a86dd4006e02750513807fa15cf08410e3087bc415ce0adb05718000c04420f01067081904368204e105108010401c2078107c08299c14c60aeb00ff4298e14c61c7c8571c7bc410ea01ff0571831f215b701ff0f9887e5404a208e7056d87bc435e209e28567c718402021ef106ba825d41a4a0acf0e3482aec3e490acf8567807fa01f71c61008087bc401f60d7502ba8129412ea032f00ff8380415a61c7c8197c2ea4132e0f24807dc03ec006e1ef1019786bc43de201ff0f9887e5404a208e704f1c7ed402ea1e7504f180b02065f0ba90e348265c15760684801bc7bc414ea1c69055d871d201f71c7d008087bc401f60e75033a869d414ea07790ea086d043f020f81013a82064006e1c75063a82e94065d00fb84208718401f600b90f9c83b1415660819079c82aee3882032e807dc71f418fa01010f7882d4401f601ff01428265c18fa025102188308404c20abb04fd8068c128606f104bd4068e03460f8084fdc1e0403471f810da08250a12f708a700b782aba14070781053383e02152f0f41054b8205a14cf08410533871f2128706f104a1429ae10820a6b0e3e4294e0b6a06b50cda80efc3e620fc10520828440b821c0107288294414a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b500cdc244c11e606bf0d6a80edc1296069307e08170413fa03690585c39c43b420b0b022041a4e3c02002107e08252c3ee2036902e08175c362a069302204178e18fa05e300cd8043c09bd04bf804c8000c04420f01032086d04144200410dc680c4411e606bf0343812fc05f20b8505b381112097f04bf0151804120d0f0687016b4076e07d60787078c8076a008f010100238146c0a9e0b6e81b7c1e441af90bcb85e580dbc1c8a07eb0e2242f2e179606350f58814cc3889069381da809f2102f04a1040b81a4c0b821bc5024d4175e1ce21a1102e08700437820a11022d823020d7706bb0f5880b5c0f1a0a110e00868440bad0b9b8ed482e6c16361c450207819ba17370b9b037881bdc0cde0c44837bc02640dee000285cdc73f417360065004c8000c04420f01032086d041442004101f3820a4066e1afc81f3c1bc407ce033700b38025a173706f10d7e819be10821c6105af819bc011e0b9b0da0831e438da0b990fbc8396402260d79078c874b415220c0b00c18045c36c2075701b086d441ea21fd503408187401220ba700a0807843bc2046d00b781c42022f08410e3080404006a0c61065c812e40ea2068d034086dc4022e00a900f08778402de07ed03888106c0bd60cc90081814ea16cf006505b342f5e17ae04650432801940132000303ec81004044207b90780833840c8206a10da08138411c20a2107f480c6410d2004107b08038402360829006b8296c187d00d7806b80c741836033700224035e3b521c7d006b87814126a0c05052d816e412160e9d0531835040a821c4102a181e6a01af00d700f280afc170e0a5b01a340afe14b602be85c3c296c170e07ff00c2871e438820303041d8112c105606e707a24035e0dee0337015182114170a0259006b8316c08b500d7812c8035a0dcf06e70e30800fc0da208970dc88314405320e710cd4817043ea20e51006882adc114500d7819b812fc108a00d7012241bde066e0c44808dc31f402360cb100468333409620c050e1c830d4132205c100508296c3882058505c38059c0de204bf037b4046e39fa011a860dc296c1835011b863e8046c154202a100a6824d414720ef50520828440b821c0102508028410a21a11052d82614170e016703254046e3b521f7d008d8296c04ed011b80fe8046a14c71f2d0e2081e6e01ae0278808dc046c170e024b03ff81e6c38f1011b808d825e414b60a6300b3c1bc402cd011b83cd8296c38f206f1019b82e120f37025903cd4298e0b721c79053183d12119f08cf0e2240a1e0942020107a080a1c0b821c010fa082904114200c1008d41e6e1076079b022580c7c119508f38250808041e82081702e0870043e820a4104794252e12960fc0809dc7c043a82013b04a08208c38f9044b82e880f44089605c10fa08774418a202f7014142f5e14b601fd0e7e82f5c3dfa048302da874b41afa06f1053483df43efa06c704a182e1c3e5a008f05c24250e12861b41002082e6402260a4f05c24044e1082011300f182dba0d8f08410ed481b1c128600470da0801041096083b006b818cc1056074b05f18216c06a609f5009b42f8e17c6051b05b7807841336094083a5c78040e9601d281a9c0d4c10b506c780f282e1c0ef6008f05f181b1c044605368241c71043b5204828343c2904142205c10e0086f043422068680edc3d1403b6078482f1c066c0bc5048386be81bc409060b87004786bf209070e01063e8120c004a0af10f8a80bc40c0a0a690019839b40f4e040b03138694411120845009f8029c086e006b030341e9e3a0a07a706058211209070a6902418116c18b60d0503d38302c3889048382418085c05260afc810bc035c06f9053b8e30825043aea0579053083a8418da01990da8822740c8206a1029d8085a090707a70d7e8302e011e0b5f0da0871b43f020b9906054078e3bc2046d0db88078c09050bd7863e832c4011a0ccd0e1c816140de20bd70301807943b52076f0f5881e34388204c50534830d41322059102e0873040942027103198241410a60b3e8301c76a40c06076e8429c6d0416be0c4483b7c29a4186a1c4104c8876443ba205c101c887d04094200a105c880f441196076f04824296e18fa0a5b012542d6e05f20b5e80edc0be403b60b5b05af41fae05f2008f03f5414ce05f20c110089413ce05660c448125c3df4028d0bcb85e58092c096a04f285e5c07641796053283a5c2e440e9608528451c228c18f901478e208051a174f0ba70e3e4051e3afa1da90fbe8051a081f0099019b8000a0c0f1ea103038103a066f03370e3e4051e028e037e84cdc04040fd6099a8089c350402260b6e828dc29841dc206410d7082b840a35037f818880dfa028f1cfd00a381afa1077083b07a080adc04e5083b825083d040b821f4105208264401821b910628820ec17a2032285edc2a440d0e1af8842dc780410b60bda828dc15041a821b710d18821040a361c7c85edc680409421b59015b82f6a028f04a1010083d040b821c010fa082904114200c101888051a18a71ad90629802ea10b7085b062880f3c3721090b84208718416a207b9048580f9a06070303054240f3e3c020251021480a0c0f1603ce85b7c2dbc38f905338f00870a4078a05c48527c250c36821f8105278059a0a6f008f02224059e054601668605c02641e320c0a80dbc023c170d02a380328000c054601b683f5c1fac0a6e053302e18077a0fd7053303f58229c03c500338d7c80a4e15220292809fc04fc38f90c0b842083e040f0201db0d1886dc40d021e110e468302c00650127842083e04024e01da84a5c6f041ca2094a85afc3c0416bd066f83378023c18450b5f800182d7a0237011b063e4051e129608168237c11bc38f9066f817a82e6c16be066f0047c0104011e1b41044083c04028e013a818fc0284063e05c100a54233e09de02f5002086d0416bf08810ea083c0416be013a80b3c1bc402ce08ce83b7c7cb40f4d0a0f877e8283c0eca076e81bfc29a406fe03be83c3c1e1c16d507a783c381e9a07cf) (ReplayFast.packedGroup 5 0x8501e687b34185a1bf504a6812fa03b71ef100ed82eb40fea0a0f0e224076e14d21e010f788076c3f120309039686bc438820c41014387e1203b71c7d0f788076c3a7a1d890de4834f438820c410143814f203b7057d05a582ff40cbe0a0f07644197e0c1602ed032f8283c3d59060b830582bb403b60b348305c29a40c1608f300db825341882036e80dbc06dc129a0b9a80dbc06dc35f908f384a6823cc173600ef0357423ce00ba0c41047942eee3de206390cd6868e41776094d01f0827fc16b506d38f78870f416ea0c3d021e81b4c18821c4105348092c0b720ba90f64809e405860f388369c1b4c0496003f02dc403be05ea01b682ebc31f4154202a1051c81fc416921c4505348092c18821a5104c28175c14820a11017a803bc08dd036f81b782f5a0fff1e0101848092c1de101db817a8283a007f0a0f0dca412fe14d20b9b8e20831041735024b82cc8017408d2057d007e83df404961dfd05a5823ce129e094d06fe876a406fa0bfd02fe80ff43afa1efd00a3836a403fa04fd05eb823cc097d094f8778871e4354a06ed02dc80ea41e4a0aed0d76803b4129e0099001f836a403b607ff041e81dea129f1c7d04a780fac007e0da905a381e1a0ef7077b058341e1e0f0e0443009d423ce000608f305b3400fe08660bd68161c0b0c17ba003f0225820ec18a21b91044b810a404a20e7102e080a0a058702c305ee802840b820991062886e440852025103c54283e14d20c410efe825f40afa1efd0e2080a1e1bfa046f80fe8205e102e05fd0ebe825341735081782fe806de129a01b6825fc11a417ae0791025f42e6e17360bd68125c11a4049508f3822183c02097f0a5b025f80794388208f30f02800b43a0a07ff002086d0416b608448479c7184020208f300d28369433fa08f5043687eb40ffe0a690dc6801040d4a1b41040b820a408de19a4840bc205c050e07750f588283c0d0e0aa48479c23cc063a1b050dc681ffc160a0a2f03bd423ce14d201fd01be81ffc00821b410479866d416b6031100cd423ce062208f3034380a1c048e0913009d80be403360245000b8004c1f0904bf80fe812fa050f0287035f412fe388204fd0534812fa04970791012541afe0d7e05e28219c10cc06f904bf8e7e8380418fa036f025f8009415e206050d0287914112a01850e8282d9c0c9e03f30696825ac0b8204a10de08003c07220b9105ed80acc1089000f8f788293400e2000e84b5c7bc412d503f38f7881afc073a04a102e0825ae1e5a0a090007412fe097e0585048282d9c12d606bf025081704132203f284b5c25ac0d7604f2825fc31f41afa04bf055086d240fe20b49022d834140bae0a410660828440b821cc10e0081284129206bf05e582d9e16ce0b06825fc12fc021e037c8489c0c44122608f3035f80edc00420fc104a581a4c131e05c10585827f2021f010f017c8023c16be1b410fc08049c008e0b068093c3c643a5a012705834043e0622010f047981afc0bc6068705934043e0f0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1db02778010436820f0100018233a072f024b062941ffe1a220816838fc78040e3e1a4900bdc3104102d071f862081c7a102f0bfd040b41c7e38820a69038f4205e14d21ef1040b83734027207cd05fa821b404960e8504a7805ec0ffd08178420871f43de2081703de86ef4365a1d89069e866f4049606ed04a780b340db2071e840bc0404102e00f501cb4205e072e05890cd6812fe049604be81cbc71040fff1ef103ff80e5c17f21e3904c487a2404961e8504a78314c3bf107ff8f0087bc4109a09390d7883a9404960c5303ff8253c190903978e7e81c7e00ba097d012581c7c3de20f5d0d1c808e407520c5301cb41c7e169605ad04d6812fe18a604be85a5c7bc416960d3d0cde81bb40de2094f016681c7c102d094f85d487cb403b50b4b8f7882d2c354a1e7506298253a16970b4b0161813f408650b4b85a5813f418a607c3032f410ce16960433032fc197c167601da825fc06b4097e02ec8629c09643bfa1ef1062987af43a121b3504528175c0fe90c5382be82d2c18821d7d0629836a407fa065e825fc3f34097d0397875e83d741872039705dd412fe3de205ad025f829d2102f08410e3e87bc40f7a1bfd0dde834f4117a053d040b81bb20cbf0bbb032f4314e18a60b4b01fe8296c0b32071f05dd8182a0e3f02c3038f4296e028e03a90d5280bb40b720ef10305836a414b60d7c825fc3ab41752065e85c9c7bc43eea0975053a82e4c3ce901db81fe82e4e17261ef100ed870141f1a) (ReplayFast.packedGroup 3 0x6d2840bc205c379203ad0f66813ba102f1ef1040b81fd437ea1dc90d1c805ec3bba07ff0f7881d3c1725081785fe8205c129f05c900014205e38c200030152870b4114a1da9040b834441e4a094f038f833b2119f1ef1039686cb4110a1af107528129400071da900ed41c7e3de2017b03e486f243eba03c90ee4837240b921da9038f413be18821da9040b41ffe3b5207fe825fc26b43b5204be8369c76a40da5017b8ed481b4c02f61ea505d680eb4072d06d3849a81b4a097f1ef106d6816b414ea01ad00edc076c0f9a058901e4866b43b5a0bcd025f4076e3c0201db003e80624181a017a80edc03f43c02071f01848742402f5071f838f82f1411e21b35051c80e5c1a0a00ed0125826141752)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5990d2c82ea4059a0a69012c876a418820b4a80a3c1bb41a220146840bc7bc4102e094f0e168000c37e9094f8f788253c0fea1dc902774253e129e024b00ed80e5c1a0a07fe81cbc76a4072d01db8ed48076c18a60cec8125c2ea40496098507928310414b508178f5283724085a04ee8467c233c09fa08170d3a812fa102f08170369c7d74180a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe010f788233c1b9a1c21058e80c7417ea086d0e8e8000a119f1f7d0467836a4102e088503694205e17fa08410e3e87bc4102e07bd0dde86cb437920d3d01d687b34028e) (ReplayFast.packedGroup 0 0x8cf8f788233c17ca03890ec480fe413121e8907448000a119f)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x10400200000100080200000a020008042090020040020000000000, 0x4000000000000000000000000000000, 0x400000000000000000000000000000000000000, 0x104002000001000002000002020008041090020040020000000000, 0x4000000000000000000000000, 0x1000000000000000000000000000000000000000000000000, 0x10000000000000000]
private def outputSlots : List Nat := [1081, 1598, 3646, 1127, 1022, 2046, 4094]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat}
    (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w)
    (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56))
    (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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
theorem Packed33Bank.L0Proof : Packed33Bank.R5.H1 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b42 b45 b49 b56 b60 b61 b72 b77 b84 b96 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R5.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 61) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R4.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 77) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b77


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R3.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 20 ||| pos 27 ||| neg 32 ||| pos 38 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b38 b39 b42 b45 b49 b56 b60 b72 b84 b96 b103 b106


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R2.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 49) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L5Proof : Packed33Bank.R1.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 96) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L6Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L6Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L6Proof : Packed33Bank.R0.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 32) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L6Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main (Packed33Bank.R4.main (Packed33Bank.R5.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof) Packed33Bank.L5Proof) Packed33Bank.L6Proof)
