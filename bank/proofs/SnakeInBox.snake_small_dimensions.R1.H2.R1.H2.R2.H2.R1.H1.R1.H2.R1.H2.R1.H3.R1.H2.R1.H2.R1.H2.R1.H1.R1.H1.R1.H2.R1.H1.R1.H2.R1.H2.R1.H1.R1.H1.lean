import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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


namespace Packed32Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,true),(35,true,true),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,false),(35,true,true),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 114909770817677) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 98416693764227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412517))) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258023)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (leaf 125908377215173)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 56629748359175) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 119311307530389) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 65427317907527)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174))) (.fork (leaf 119311441748119) (.fork (leaf 135804116164807) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348761) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762026697) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)))))) (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4227377) (.fork (leaf 4292913) (leaf 4309297))) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))) (.fork (leaf 4211027) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080734260) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (leaf 548875))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (leaf 1925339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087563907))) (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 108311895646339))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 79187223900077411688054791) (leaf 79790579942186610048679940))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 114908697059469) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222285795459) (leaf 29139004465157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 47832447049751))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 123317222723171364021371016))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 10671595675) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 106113677861009) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239321546759) (leaf 56628003266567))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 26940786663461))) (.fork (leaf 22542605918217) (.fork (leaf 26940786663433) (leaf 31338833158153)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 90068884532266470469812234) (leaf 103915460059301))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884109) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 106114751783057))) (.fork (leaf 64325255864341) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135801968418967))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 138001528610971)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 96114251522628260181950494))) (.fork (leaf 4362592317) (.fork (leaf 4362592289) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 12953575601) (leaf 12953559217))) (.fork (leaf 12953460897) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 56630687948871))) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933703852041) (.fork (leaf 99135754491495030974873608) (leaf 137826103698205960868233352))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 52232238784583) (leaf 61029271347279)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 114912724066449))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 134705007206611) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 134704738771093))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65426780905495)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 118211661586583))) (.fork (leaf 135804116164759) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 119311441764505))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 67626072629275))) (.fork (leaf 138003676356763) (.fork (leaf 139103053652125) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 15772459235) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (.fork (leaf 16309379299) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 134705544192165))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 136904835915977)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004481728683) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 61029808201775))) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 132506789224625) (.fork (leaf 149915694034844014924660912) (leaf 138005018599603))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582258228) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988790) (leaf 66528440393785)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 136905775554793) (leaf 136905641238745))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 141304224768245))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245757) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 4309251) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276489) (.fork (leaf 4292877) (leaf 4276503))) (.fork (leaf 4227357) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4276517))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4325683) (leaf 4276533)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4292927) (leaf 4260161))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4243795)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4276567))) (.fork (leaf 4309347) (.fork (leaf 4227429) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4292973) (leaf 4227453))) (.fork (leaf 4325757) (.fork (leaf 4260223) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4456847))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4538781))) (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4506029) (leaf 4506031))) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4555191) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4489663) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4456903) (leaf 4538825))) (.fork (leaf 4506061) (.fork (leaf 4489681) (leaf 4522453)))) (.fork (.fork (leaf 4538837) (.fork (leaf 4473303) (leaf 4538839))) (.fork (leaf 4456927) (.fork (leaf 4506089) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4555257) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543470124))) (.fork (leaf 15771992108) (.fork (leaf 112161863598126) (leaf 15772008494)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 112162266251316) (leaf 12080341044))) (.fork (leaf 12550848566) (.fork (leaf 112162400469046) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 136351656640566) (leaf 1925307))) (.fork (leaf 1990843) (.fork (leaf 37850546188) (leaf 38387613732)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 5046837))))) (.fork (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374525) (.fork (leaf 5374599) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 46847615557))) (.fork (.fork (leaf 47653020231) (leaf 48458424905)) (.fork (leaf 49263829579) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 23 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 2 (by decide))), (sz.lift (by decide) (m.bitC 23 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scStep1C 5 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩, ⟨⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1b0c0b0d0186874303436050c190d048680430783707060306868341418041b0e0606068103060378203000343fea0ff417f581fd06fd417e807eb877d037d40bea19f409f5807d07bd41de80debe1af40af5017a873d033d604f418f5047a803d07dd707ba03ba86dd416e806eb0eba06ba815d065d7825d005d43cea0e740675869d029d404e838eb831d011d430ea0874007587ed03ed40f68376bf05da01da876d41b680b6b0cda04da806d43d681d6b81ad06ad4156a02b41cb5832d012d43168116bc01683e6a0f35039a0d9ac1668066a1d340d35c0a68326a0935009a0f1ac1c680c6a1a340a35f011a0e1a830d40868306b041a001a87f541fa80fab86f502f5407aa1dd40dd581750675413a803abc3da81daa06d50d6a056ac05a839aa0cd404d5c31a811aa00d50faa07aac0ea836aa0b540355fc3aa81aaa05550caa04aac02a83caa0e55032a0d2ae0a5402550e2a83150115618540855002a0fcaf07ca03ca86e541728072b0eca06ca81650665704ca00ca87a541d280d2b0d4a054a80a507257c1928092a1895044a004ac3e281e2a07150d8a058ae03141d15068a814506456091401150f0a070af030a0d0a828540428382b060a020a860502057000a0ff283f942fc80fcb0df205f280f907797e0de405e50cf28279007961ee40ee5037286b902b9701720e728339409c831cb0472007287d903d9781d906d9416ca03641d6583590159432c812cb8059079941cca06641a6582990099438c818cbe046418650432801907e960fa407a50dd205d2e03a41da506d281690669609a401a50f520752f03520d5282a940548394b0652025286290229700520f9283c940e48364b05920192874903497f814906494124a01241e25838901894344a0a240225c3848184a04250c120412c00483f8a0fc407c5e1bc40bc501e287710371605c419c504e200e2e1ec40ec5036286b102b1602c41cc506620262f863102314018a1f440f4581d106d14168a03441d45c1a880a8a194504a200a2c3c881c8a06441a45e0a4402450e228311011161844084500220fc2e0f8407850dc282e100e161d840d8502c20cc2fc1308030a1e8507420342c3508150a02850e420642e048418850442802107c160f0407050d820582f01820e82834140a08320b0482008287810381703020d02828140408380b06020202860102017c00083ff20ff90bfc03fcc37f017f203f81df9c1bf00bf219f904fc00fcc3df01df206f81af9e0af802f90e7c833e013e618f808f9007c0fbce0f7807790dbc82de00de61d780d7902bc0cbcfe097801790f3c839e019e61a780a79013c871e031e7023c0c3c821e400f03f7307dc03dc86ee02ee780ee076e41b7205b819b9826e006e43d701d7381ae06ae4157202b81cb9832e012e431701173e00b81f39079c81ce06ce60b3803390e9c834e014e70c9c049c804e43c701c73031c0d1c828e008e7870e030e4087218380839800e07f641fb00fb386f602f6407b21dd80dd981760676413b003b3f0f6c076c81b6435b015b3016c0e6c8336409b031b38236003643eb20f58075986d602d6406b03ab3c1ab00ab2195904ac00acc3cb01cb206581a59c14b004b21c59062c022cc30b010b200581f99f07cc03cc86e64173007330ecc06cc81660666704cc00cc87a641d300d330d4c054c80a60726783260126431320898009987c603c640e30363382c600c643a320d18051986460246402303c33fe0e1806190d0c8286008661c180c19020c860602067000c0ff483fa42fd00fd30df405f480fa077a7837a017a433d209e801e987ba03ba40dd035d382ba00ba439d20ce804e9863a023a401d03ed3e0f6807690db482da00da61d680d6902b4865a025a700b40f34839a40cd034d305340134871a031a7811a061a410d200681fa983ea01ea43750175380ea076a41b5205a819a9826a006a43d501d53f03540d5482aa40550395306540254862a41150015387ca03ca40e521b280b2980ca074a41a500a53c3250125201290f140714c0c5034520a280229c3850185204290c140414c00503f920fc807c9f0de405e480f243b901b9302e40ce48272403903d9383b201b2435920ac802c987320332409903193c119001921f4907a403a4c3690169203481d49c1a900a92194904a400a4c3c901c9206481a49fc149004921c4906240224c3090109200490fc407c4e07881b8905c480e2076260d8805890cc404c4f00c40f4483a240d1035130544014487220322702440c448222401103e130784038486c202c27c06103a120d0902840c84c121002121e0907040304e1a080a0901048702030260408180904040004f0ff807f885fc40fe037e305f801f8877c037c702f80cf8827c403e03de30778037886bc02bc7e02f01cf10678813c063c608f000f10fb883dc01dc70db805b880dc43ae01ae302b80cb8825c005c7879c039c40ce21a700a71809c071c418e008e3861c021c400e21fb00fb181ec06ec417600763e1db00db102d8866c026c601b01eb107580358e1ab00ab10158872c032c604b018b104580058f0f98079881cc43660166301980e98834c014c70c980498804c43c601c6303180d18828c008c7f870c030c4086218300831800c07f441fa207d01bd1c17a007a21dd106e802e8c33a013a201d01ed1e0ed006d10d6882b400b461cd00cd102680c68e08d000d10fa883d401d461b500b5101a80ea8f83540154432a2095001518794039440ca21a500a51c04a038a20c5102280c28c10a000a21f900f91e07901b9105c880e4076460d9005910cc804c8e01901e91074881a406a460a9002910e480648fc09203122089100480f88c1e200e221b1105880188e1d100d11028886440244601101e1107080308f0d080508808443820182302080c088204000470ff007f081f8437c017c301f00ef0837801787c33c013c201e10f700770c0dc035c20ae002e1c39c019c204e10c700470c01c03ec20f600761e1b600b6101b08758035860560196104b000b0e1e600e61033086980298602601c6106300230fe18600861003087e803e8607a01ba105d080e80768706d002d086684134003430f50075081a806a8782a800a8439420ca004a186280228401403e4383c801c8436420b2003218748034840a403243e092001210f108388018861a200a21011087080308702100c108208400403f8307e003e086f002f0780f0077041b8205c019c18270007043d801d8381b006b04158202c01cc183300130431801183f00600fa083d040e80368305a001a0875041a800a8386500250402821e400e4181900690414800483c3880188204410c200420c00803f020f800781c3700170203810ec006c0c0b00330209800181f0f40074081a043500150301400e408320012070c400440802043e001e0303800d8082c000c078740034040a02190009018040078041c000c0386800280404021c000c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86705ed828ec1bb617c71de4498a63eda0a930f898a6843f66173d0be387f1c17b61fdb047d8329c74020e429fe4c32c415261fcd041682232779316fb12184af261162084b05a5881241ae12dc986c182b74113125c98632827cc3fe60df30405826ac11b636489b64c2b7418d126c99ce88269a75930c01051c82284187122c986f9826aa799317811664c37cc13e534c986338399c17b60c3b05d38209c60e13f498fb68224c3e2637a104d18319c1b3a0bdb055e823ec73c1354986a98b5841835394987658372c1be6080b0bad836ac6c9332d104f2499263f4e22609d24c5ffc17ae1efd073b489263dd209e91d684b12649020ec29a24c30ec104d244984f18203a70930ba304494a126199a1ffe9824c5fcc1b1520498fff82eb413112f898400836843f4217809dc4cce2414c92b898f928301267130e83049282d627b131fff06b682eb479112589854985f1c104e30a105ed830ec174e0e670f898224c19c620209944c21f46161228994388274a79131fff05b689a441ad924898600832c43eda0a930fff831b4161a0ac307618950470120b530fd9831cc1b061f95046e82b744c120b4114f8822b414120e0906104982618020cb1056a8353414621f21067885e4410122bb09c04c300419620a650fb682a4c13a60e4304998cbc416660cd50b9e8a7c416822171067887d2449e129f18600832c410aa0d8d06e082b441b221f9106c4833c265e31f6d058e82a4c16a61f031e58493c618020a6505498adc413a60843075e8230c15422bc106c14adc614ca0a930fff831b416a60d250436838541a9a0e310432485c619620a650fb682a4c14620d4d05c48312414921fad04d08385413a608bd1438c5ccc118530718fb687c4c6762089297d8c5fcc1a961ff093d8c970411853bb194d082b0a57630b0d06c84cec6134623b18f71836727b630aa704d382f6c18760c670fd38de82636317bb053d82f6c12760ba706b38f98275631f6d0b9a82cd43f2a28309e58c390c11852cb1851d8219a6963089304fc8e2c62f4e28b18fed82c1a61630bbd068e482c611620c65064982f142f8a37109d98c5e8c11652b3185e282792666317f3061548cc611620c650649825141a8a09e49c98c38a41a39293185d6835c262631f2d0459484c610160b8a9f18c5db419261ffd040182fd274630ce304b94a8c618ce09a712a0488c6147616fa9e18c331c1b8e26109a18c7f6c3ff524319cf08e0c649a208989418c33541b39303194e88269a40630de30421825ca5fa31fc507194df461ae2094b06d68382c15b60d5291e8c5cd44022085505a04d7461be6098a92e8c20c42f0139d1861d8291a53a30c3b057d4c7461d8631c105614fb4612f60d089768c29943e920c110fc84eb461b3a0ba905a04cb4618ca0c930fff82dcc2ee60d529268c30043eda0ea90554883461b3a0de905a04bd46180239e1044c87ba413520b4099a8c5db42ffe0a6b074d828d4106a085d073e4a5461a42178098a8c21ac1cd60df306058212c2f1620509d28c31941a621f3106c2830c278a30df304058212c2eb60e1b1428c2db477220d6c9028c22c43e62173104f889e4611120d709dc8c22c419261fff05d6836b45b230d7106968354a4b231fff05d6836b46622289105b64fa463efa097d06ce4da4640020b409348c36b451213a91871d889041bb6083b05ed830ec174e0e671bd04e24617b617ba9448c22c419261fff0496838b46e230d7106a98252c1c160ada9988c22c419261fff060d8286c1be617f3042585d6c3ed60d7106a9834b418e92611854987ffc18da2ea09908c29943eda0db91cf08226415860ba912f04a0462fa6301187598354a40231f6d059a85cd42daa2fa093f0c7db411f60aa7076182b0c73c20899056e89786117a0d9c9cf0c29941b721f1898f0c2cd42e6a0ac3076187cf419ba0d9c9d70c2f6c154d2ae185538269c17b60c3b0be38319c3f4e3aa09c70c35c42f5a0d529870c22c418ca1fff04a4835241ae12761864987ffc19d6175b0f7a8f5861b5a0d5296b0c37cc2eb5356187358302c1ab539618fb687cf413a9316185dc8299242c3080b070d4f9863eda246105494d98617b60c669330c21542e693a61853287e943f5a0e489130c7db411261f1304d18988248c308930f898338c2dc609d30651836725f431f9506ce4de863eda0a93044987c4c154609a31de08274a5b430a93055182ccc1b1939a1955082a4a53431f6d044987c4c134638209750c32341d1a0d3304564ea8674420a929550c2a9c134e0bdb061d8319c3f4e24a1844987c4c154636209850c2a4c2f8e082705ed830ec154e0ba707338230c11261f1305518c8826a430a9305538269c17b60c3b0be38319c3f4e28209b10c338c13a526218b718367274431f131e108c8863f6609d29110c23343ffd3c218fb68224c3e260ca31c10c5cf41b39282184498ff044043093304e94ff063eda08930f8982374778308e306ce4af061c4a0d4d0739838527b83092d06b84b7061c2a35c185128274a4b830c8306ce4e7062fe61f6a94e0c5c441ae131c18fb682a4c11060a8317204db0619620cbb04dd85e442f120a909160c7ffc141a0df49660c224419e134c1860d837cc19d538c18fb682a4c18860a4306ce87c0c13a53741863283b1418520c5895a0c5f84168133418621836724683081106784f5063eda08fd06be836724a831f6d054983b0c15860c8307418b9061b3a084304e94990618021f6d055483aa470012241849d8289a7883080b05254b10614ca0a930b92836943db209d305c183a0c11852f81865882994152608fb067d82bec17b61fdb061d85eec100e0c670ffd826ec1b0e2081124083854174a17a506788274c10220e8304c88376416b12481853282a4c19e616f304e94820619620a65054983894124a0de506788274c19220a43071c4b40618021f6d057485ba416820d9d0bf082aa41906099104ec8356274030c010fb6822643e320aa9075482ba42dd2380186ce8a00616820a271000c24ec1c75) (ReplayFast.packedGroup 6 0x20558bb68324c1b860bc3060949e5640f21ffe9dcac27c419a12b9584ca838d2672b2e9506ce48e566b2a3d95851a8dc541c6935958fff821ac14d60df304058212c1c363014974ac5f1c104e0bdb061d82a9c1cce248106614f2562e0e0e84964ac5db43ffe0d1d058d87c6c1be6080b05258283448293715840087cc42e620ec1198ac2c842f0123158fff83834742a2ee50435829ac1cd60df304058302c10960e1b0bc58c052742b09f30ff98c8561be6080b052589052582b0a1104c185d62482b1fff04c58306c602b358505b64805618020ddb0f7d8201c16820a991d644af9619620a650ba487d2419e12de58bdd831ec17b60a3b0bfd82fec1d320b589f72c5d441ae12ee5840087ffc1c1a32b89d72c299415760dbb05ed828ec18ce0b871852493962e1217309c72c2ce42e720d2e9872c22c418ca0e1906e582f2c10160c0b06d585e2c13ca1ef10f984b5963eda0dfd06ce895a4164d29658ba88c5963fa2178090b2c7bec100e38e89732c7c1c110e1fdb061d827ec140e38e89132cba9458c93c65843c8221258cb0c650b9c830a46ed13865865882994152617c70fe38209c17b61fdb061d8261c180e0dfb070a8820415320839061c8324414860cf106928274a5d4b0ecb05e5837cc181609f3042585e2c65893ca586788274c19c61fad04b94e2961002264506324c29649020e149052c2f6c15753f258bb68324c3ffe0e0d18928a8941b2634c505098384c1c7a08a3051a8a49665b21f9a9892c5db4698a0a130709824f41c7a27c5051a4a89611620c930fff8bf14798a0bcd0be683adc1cda3025860d8bee47f8b0df3058d4bf1611620e71168249f161cd6096b06058382c2f1617cb0f9885de4143125c58400822c43e620c5110e2c296c16b60df30705827cc10961f8b1962c7cc4733217309e62c7ffc1c1a32789a62c356c18160e6b10624a31610020ec10bca483163ffe0a0d1e3c4bd162f960e0b04b549d1610d60e6b06f98302c1516178b061885cc26a8b0a65061285b4417f1294584008319413161f4b076587cc44c8b0e19050c82b045b0932458400831942eb608db056d837cc10160e0b04c587d2c1d961ff304a587cc42e620e19050c82b0473322d858b9c822a26b0b205106b6496163ffe0a5b1a3c8256a630b0cf104d2832127d0b0aad04264ba16147616fb044c49a1618ca1fff0535886e410161f85070d82db41ada0e2d0649821ac18d60e6b06f985fcc1816175b0fcd8356c1aa608a3153c4b416100208b10bb687ffc15020e8104b085d847ff20d6d060d8386c1be6080b058d829ac12b634b9068e836f4146a0e3d163c8284a7ff3176d064987ffc43f20dbd0fde8abe267f30ddb041d838ec17b60c3b049d82a9c1cce0a2712a0487e62eda0c930fff8c9e461f234b9157cc347416361f1b06f98202c183608db05b68a3e61c5a3d60987cc5db419261fff0435831ac14d60e6b06f985fcc10160c0b058d85d6c3ed60e1b06ad8347416da09950716839d41aa60a5d153cc3acc102532799e3c8b1e443713c7985aa828d258f30a4506324d1e61be6080b070d82db41ada20798496838b45b712fb9840085db418360e1b06f98202c13e60a6b135c4b6e611620c930fff8212c2eb638e098dcc7d54146921b986498c0e43ffd2eb984f9837cc14b526b99a5c834741b7a32b9851a838d411aa0d950bc04d2e6132a1fbd071a4e2e6132a3c38945cc3194148a0bee905cc202c14d53f3984588324c3ffe0b1b0f8d837cc10160c1b05258236c6a730b6d06b6824b41c5a38e0989cc5db418360e1b06f98202c1636095b068e836f41ac60a129e1cc319419261fff0fb987ef41c6a30398435829ac1cd60df304058302c2eb60e1b06ad82db41ada0a1307168c0424bb30c0d0fff4e7664b92178094eccc56418c931d98458832c43ffe0a2d0496834241ae20b0906784cb662fe60c6a916cc8c641aa53cd9868e8b36618fa30589a6ccc6a4490124d98be38209c17b60c3b05d38399c63d12f59846e836726eb3286905c549d662e420e189dacc35c456b30d1106e88af2246b30c651e4c85e14119d35598fd68290c7461395986c585fcc19553159876282e6242b30a650fff831b4174608930bd387f6c160e0cc706e382fe45b420d8d0612822b250b325e907654c1661a520918902cc22c418ca0c930fff831d41cea0bf119ccc38b46cd20d709eccc5db41a5208f90fce82462733308010458823443ea2178106e8835c26d33176d1cf48246275330ea505d28b262653317c706338e3027933084506324b26619e20c790b68827e2713308010bb682b246a3120998bb6838643fd20c5d045449c6619a21f309d8cc2a4c16660933044648c6618ca0d2306e2838ca6a3308010bb6833243fd20cf6988cc2f6c2e8d2119860387f6c14cd2e1984e98367468920e669d0cca5a43ee92a19856a8da4264330a99061c488661b3a0c4304614b0661ace093b053d490661d0609d29c0cc7e0c2fe928198fb68376c10760e3b05ed830ec12760aa707338289c490227b09ef4c7f6c3e0d2de985ed823ea6bd30bdb0b83497a61be6084a9cf4cdda410fa0d1c98f4c2a4c11261f1307518d8826dd3246906d749ba610020c650bb68272417ee16f7076287de269d32b690549493a6148609d29c74c2a64107128e98600832c41ca20d5105b88f0c26ed3176d048c820f43fd12b698fd9831cc1c992369846d8cb427ad308991d508d5a6596216fa92b4c2f6c2f8d39699b308920252d30ec318b4c7d1c3fb60ea69f34c84c41c352e699b3082e9a6cd30aa506a9499a62f0209f30ff9837cc10160c1b046d8cb447b1124698517830a413dd286990b082db260d31f6d05498268c15462e409bd4c32c414ca0c0904848385267530a93044987c4c53420aa30fd98209c13a631a9861d8399a43530c010fb68e4a44e520ba7043382f6c14760ac7045385bec73c208bd057482a841d420e430549831cc3f660d4c9394c224c53420ba304d185f1c17b6177b047d831a41131392993148a4a6174e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f51aba4a80e179617cb06058382c2f16096b1eca4900e2eda0ecb04358c00e12320b5d071a4fff662c23fec97fec319414ca1fff044f82ee469fa0d730f798397c188a09e504d5836ac1be6080b058d8372c12b63699197e8233445f932fd994485db245fb176d1546835741c2534fd863287ffc1c1a28490422831943ffe3d7d0fb9829f413ca2a8d06d5882e469713d7d8bb68397c7bba1ecd12c48c6c444c20ba70bd382f6c3fb60807070385c1c18ce0b0713de827cc14160df30705821ac113637bd1f6e8bef6418a0d1c9bdecda742ed927bd840085db4507a17bd063e834741636171b06f985fcc3e16098b0765820ac1156179b0745824ac1d560c5b0b9887cc42e460b6304e882d44627a1fe9047c829a41a420b6f0668830c417461f410bfc839a41b320c790bd782cbc410209f8989ec200414ca17e90560828142f020cd10bf78388414f209e3066c821e42f5e0ea506424a0f62eda315d06f982c6c7dba0d1d177282d544b3a176905b489d127bbb176d1fce8f97462ba0df3058d8fd741a3a3edd84ca838d418d60e6b04b585fcc18160e0b0445832ac2f1617cb1ecc87cc412320b2906684fd7610022ee50faa839ac12d6259d06058382c2ed2178b0be585e043e620ac1048c4c5761316086b1eca4f9761002176d0bde831f41a3a0b1b06f98262c10d617310f98820c42f020ec106aa820d240bb356d0bb64fe762eda09f30505837cc1c16086b044d8d6741a3a0c7d15ca4d6762f7a31b892cec38645e8a0a3494cec98747d5a0ac312a08ba765cd233a89b4ec31f42f7a0d1c9d4ecd534553b209d194ec2aec17760bdb049d85f1c18ce0da718e84a27619e21fa504e94827618020cb115f28bb443f22179113a6833c2663b0ddb041d82f6c18760aa707338c742723b39e116d682262623b0c01112487db27c3b1fff060682ab41cd9261d9bf682a4a743b0a8319104a876175a0e6c990ece56419f1221d8fb682b0c1d86173d17ac49076180239e1044c826a41d420b409ff6c2a4c63da37ed8be38209c17b60c3b055382e9c1cce2ded856183b0c11261f1304998c88263db1f6d17b682f6c18ce2ced0fd38219c18760a3b04d38391c63c12ced844987c4c754230ed136482b0a61db1f6d0b9a8f5b416692f6d8fb68211c174e1735059a8224c3e263d6d8b6e832f41b39356d8bee820f41409396d840087cc42e6208d118b24f9b610560c2b06f985fcc13e6084b06c58cb1244db0ca105a04f1b615ba08689636c2a9c17b60ddb05538269c17b60c3b1fd6c5f1c4f592fad996285dba6f5b1ee90f8c49eb6148e2bac9dd6c5f442e612bad91e883002675b0e1504fc8269418f12dad860087db413520da910684a6b61876087b15f2486b671220cf09f56cd4847b622ae1174a49ab6100208b104b082d843f3122ad9d9682b3a795b176d0bad8236c1be6080b076587c6c605a0e19048c8305c1ad239309d96c385c4662302d0405836aa7a5b0e29048c4b4b6100208b1052d82d6c1be60e0b04f98212c3f160d710f9885cc4545b175112e84c8b619260d530bad837cc2f360a5b1c16c228c1c25282d85e98384a605b1ff306e587c6c12320e2915e649f3614860c389de6ce52418c92bcd8bb68be341a3923cd8bb68306c491a0e1a9ae6c22c418ca0c1b068d837cc1c16084b05d58acc41ae126cd84588319419261fff074482a94599b354904b64d33612523a8d068e4e33616ba0b29061a85c842f013f4d86b883a2413c9374d8baa828d24e9b1fe1044882d02569b0a290b70824642f32333104e54d5362f763ae1043d829ec1876093b04138359c6499364d86b38c7424c9b3ae50fc84e9361c2a0bdb04c34c9367a8231d09126c7bec100e32189626c5db41d960bcb06f98302c16360d5b102a834725f1b2e8d04004de361002176d04c583b2c528a370d0b9887cc412320d1d069082b041136178107058282a5d1b0919070c828a4751b17690bc04aa362eda099f042f88cc413560dab1246c37cc10160b1b06e58256c7e1b0d1d1586838626e1b176d052d8a514561b093d05094cc367f8a0c1a9186cce543ed93d0d840085e0414520ac10757836bc55aa0bae9086c324c2eb609db0bd98354a4c1b080b0ff94e8365f620d8a9506c251c168e0bdb051d82a9c12ce2c489206cf26458f2092e9406cf58412d9300d865482fe2401b0b510f984ffd61a0e35e905424dfd61316178b06f98302c16360bcb1b4c4f7d6116a1f7496fac7db416b21759074c87ea4668131f59e2087c6a43eb17311ae882aaa5deb0b59122a83b0a4deb0b1b190a87c6a55eb1fa904ac4cbd618021f6d0f8a8325416be098316ea4e3d619620a930508834341d860aa7075382f6c3fb617bb0fa38af943f9a0c2d047a4d5d614220d0d07618a5d61b4e093b05dd87e427ceb0c610bc04b9d61722367586d3824ec17753a75874c8396254eb0a0d0fff4c9d6165a0b6c913acbad43ff53c758bb68324c3ffe0a611d0a8a1d6472a0d8b05c585e2c3f1617f304058302c1c161f9b070d839ac16b60b6d071a8384c2fa6095d0451486d61a1a0a11047a4bad63fb60ebb0fc849ad617b60c3b047d820ec104e24309e5ac2d64490234b59b3085fea496b23550f7c4e2d656aa0c66945ac8d5456aa20b5865882994152617bb07038319c57ca09d3044c82bec18760d87070a836943f4a0c79067885b442df12e358600832c414ca0a930412832a477aa1fdb04fd87fec2eb209590fb0833141d320c430b748230c60620b189deac7db419f60ea7058c822f411852dd5868682844743125d584ee8f554124d29d58b968ecc263ab08fb067d82f6c3fb61efb0ffd83a6412b12ad58bb687cc41316178b0fc5837cc18160e0b058d839ac16b60d1d06de828d41c7a0a129daac5f1c56ab0bdb047d8226246ab0b071eaac7f6c19f608989aaac260c121a0ec29caac5db4192617fd0401839d27cab08b10fff82ab4175a3ee51d284a9563d9a2588992ac22c43e6217310ba885c241ae124559a1883a9a70ab08011d0a8cc542e61) (ReplayFast.packedGroup 6 0x37bd0fd582f2c6515205b8632835943eca32d11de685d6c11b60df30405821ac3e36271a9acdc5d6c1c360b6d06b6822c419261fff0756826b45b21269b8fed85e9a75370893054685e9c3fb60cc69e4dc260c1d86316910da4926e13e60a0b06f98382c1d96086b044d89c6a6e371fdb069d49c6e2eda37bd120183864146a3d1b869e834725a37080104588319419261fff042582c6c2eb637bd196882db41ada241b06b8834b42fe20d5305d989faa4837080104588319419260ab107448b6e4146627eb84f28ef341b563a23048c48fae10020c1b070d837cc101609f3058d8372c14d637bd071a8ceac12323aeb84e085e0255d7314b10118848c18363fc51a254d3ae2eda0c9305fe85ff43ffa080306018394c18ae087705cf836fc19da09ed04c985e4c5f56296b1f694e5ae185229d894b5c200414020d951ae98f1ac4b65366b982487daa4cd7080104c585dac3e621f41073a4f1ae10020c65050d8386c2fe6080b0fb582e2c5b660e7497d5c96ac167d37ab84c18284471ea2e7507614ceae10020dcb0535838646b571721051a496ae715621ab067f8c584628521ab840083194188a0a7d1a5585e0413e60df30bd5821ac59571795071a4d2ae69a608009255c5c247c6138ab8400829941402332b050d8386c2fe6080b061582e2c7255332b8532890ac10960df304c5820ac72570bb9040083194108a1f31056087d042f32260307574a8ae10020c650622829f41c6a09c1048c490ae47960df304c585fac11620c650fff821143e62175106b882cb4543923cb84588319414ca1fff0545833ac17723ccb055882eb41cda0d6d05728e08c1b1617f30ff582cb2799708b106b88e52c18ca1fff0fb98311414fa0b6d15a6828b41d5e0983050883b0c541a0ea7045a87f6c3e8e08f49ca5cc50c19fd294b90b98982a6297268b1bde8d12c7496084b112589c2a7497218b1dc585d6c44970d9506f9821ac1c69344b8bb68306c1c360df30405827cc14d62f8b9772838d4132a0d1c9dc5c20044316175b046d837cc10160ecb0bd5821ac3fe6328b0bc04862e11620c930fff8cb446a71268b8f8d8fce4101623689945c200418ca176d071a828d411aa1721070c8306415ca0b5d068e8fce42f29270b840085db410960a4b06f98202c1d96086b0ff987c6c2f0237bd071a828d411aa172111e14982e100220f310918afcc481629f304258c02c1495240b840085d6c11b6300b86f98202c10d61ff30f8d85e046f7a374c95f9cebcc53e6175b046d837cc1016086b0f8d887ca53e71fff19688a14243e737bd1b7982e541c6936f38bb68def45f793af38bb68212c14960df30405821ac3e3637bd071a88314172a0d1c9079c20042eda0c1b070d837cc101609f3058d829ac6f7a0e35051a883142eaa0d1d05ca85e0242e70801063285db4192617fd0ffe8200c1ca60ced04f68264c2f260d0d059f8fb4c14020d951ae9896cc14360e1b0bf98202c3ed60b8b1caa8b6ce3e8208450f98496ce100208b1063287ffc546608c10fa087b84108a1f3104c58362c2f160df30bf98302c10960ccb0f9582aac19d6085b065587e6c17960e6b06b885c8c3fd2083505d6835541ada3e3105b1835943eca17110b8482be411d217b907024a8ce3ffe30230bb587dac1be617f305458212c19d60d8b17e98f9541cd92fd38458831943ffe092d06b882eb41ada3e3105728c9526ba70c650622829f444460e3516318c08a7da70801063287ffc72a60cff0fb98311414fa2f530bc08d34e2eaa0a3512ce821ac12420df30675837d25ea708b10fff827cc3fe60df304058306c14962d5385b68d54e1ada092d14984e54e100208b1063287ffc2fc6381319c985e0413e60bf30ff9837cc2fe6080b04c585dac18360aeb0525825d4125a0d7105d6835b47c620ae512724ce4e10020c650baa8f84c7526371304258312c1be617f304c582bac108a3f129349c38841be93a938400831943ffe097505b685dac3ed60ae506f985fcc19d60d8b1f89c37d41c4217309b89c22c418ca1fff0496835c4175a0d1106b687bd41aca1eeb06e8826241816174a9f09c22c43ffe0c1b050d837cc2fe6084b067587dac1bea097506888f7027027080104588da8c2eaa29e3060d8386c1be6080b0425833ac17160df50688838841ae216f106984a78e11621fff10718b38c3f6a0bf1041a835c410d60bad06f9833ac3de92ce3845887ffc1cda3e1d05d68858c1ae120e38400831943ffe084b0625837cc2fe6098b043582bac106a0df50fda8388416da0ae50b984858e11620c650fff82fc41be216f106f082db41aca0ae51a314b18e73820c6a9a31c20043e62098b06c585e2c1be617f3060587cac15560ceb042d8232c19561f9b05e5837d416c61723049083884413209050fdc833e26d470801045887ffc2f0209f305f987fcc1be617f304058262c18360e8b05758292c66460bad0556835c42de23a509991c22c418ca1fff0736835b47c620bf10572893941ae1212384588324c3ffe0bcd0be6839b2744709c10405829ac1c6922238400823041982091917a2838d2704732551f2a8f8c260470d951caa4808e11620c930fff82f342f9a0ebf07368cc346f7923c3868e82d7418312dc3845883194192609710722825141a8a0b450ba28345c146e093706078347c153e099f06cf8217c18be0db10bd88364c3f262ffd065a821144685274384f9837cc2fd60c1b193a48d0e14ca2c4313218397c3de60bb914a1c343462871ecd10a1cfab44c3a0ac3174e8c7424c870c650fff87dcc65fa09e5116482c6a5887284914218b60a48870e3b11208cc7250870c650fff87dcc13ca09ab06d5837cc10160b1b06e58256c45fa369896c1c29941cbe1ef30fff828346d0531838b9887cc41a420ac10bc04da0e62c239031641837cc13e62a031841838625907098b0bd5821ac3e6228c5071a4c20e2eda315d06f982c2c1ad60ceb058d87cd41a3a0a3d06b485da41a7a1f1106fa4e40e48060df304f98a80c12320e2905978980e1306))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175b0ff5836ac1c360d5b07098284c12460d530759826cc12da09e50bf882cb2415f176d0435839ac1be60c0b058d8356c561a0d1c9197cc60c10013d2f8632829942eda0c931f7b835cc3de60815060a890bc143a0e1d06e18214c12ee0aed06f6837fc188a24569217c22c418ca176d064987ffc6f1e081d060e82ff41ca617b705cf836fc3efe0ced04c9833fc49020c45053e8319c17b617fb192782cfc729e086b0635829ac1cd6096b06f985fcc10160c0b07058212c3f360dab070d8356c2f960b6d06b68384c1232092d0451835e47e99394f8400838d4146a0d9517a98b93e2eaa17809b27c2004742a2a0313ac85e02649f08011d0a8a80c472a0919070c85e2c10520c0b160a839ac6b563d0c9bc7c20042eda360f14878863c1a2a0b15059b85d7c4b1f08351cc7c39ac1816178b1aca4863e4d1e0eb7044788fac4245268f840085db4591e0ad7068087bb473ad2c8f8400822c42eda260b048083ac43eee0a7d153b8b5dc10d60e6b04b5837cc18160e0b058d8356c2f963f0c9c87c24f41c31290f863283114147e1f7706a78982a6c1f0c6516078311412fe0a3f0fbb8353c62952c0f840085db46fee0d15058a85d7c147e0835053e886e26fef2bf7075b8223c55d52bf784008e7dc6bee0ad706808e75a6bef314b1e7b87dda73ef176d0f768e2e43eee314a9f7bc200411622d3704c08360418a217b704bb8f2da79ef176d064987ffc14fa23cd05b6835b41c5a3279068e82c6c3e360df304058296c11b6301105094b5de2eda0e35051a85e542f561fab06f985fcc163609cb068e834f41c312a778bb687ffc4f6e080b070d82db4676e0e1306ad8302c17960e6b18014bede1d96086b138d49ede2eda0dcb05358c00a676f176d0649825742fa60e350596831ac2fe61fea98dbc306c14360e1b06f985fcc10160b1b0fd5829ac6f7a2caa9e5bc31942eda08450f988262c2f160df3060582c6c17960e6b1bde824641c320e35051a82d747a352d37840085db4586e0d15058a85d7c15be17df171bc20d410d60a6b1d1bc37cc546f080b042585d6c1c3629f2961bc319441ae088f04c78313c108a20378fff8e2641d960dcb05e5837cc10160c0b042585d6c1c36178b19688c05273af0c6506a78311414fa389907658272c1b9617cb06f985fcc10160e0b042585d6c3f560e1b04b58862c595520d79bab8270c3efe260a9babc319414ca176d06498fd6c1b860bc30be187f0c10a60c530bab82ddc14be0a7f047f82bb41bda0b93183382114742a0bb91c2b837fc48af2a671ab34e15e10022d9717cb85e04144224e697cbc7ffc2ea21f3105c58202c1c360b6d04968936a5b2f0801128b85e042e8224db0458832c43ffe0cb506ca8c21c145a351706f98212c1ae20b090f6689624175a226118d8835b42f4e0cf1070d87f6c10160b070bc38331c171632870f984d45e4e8e0800928bc200414420a0104008300414ca0bb90f66896247522226105a085d54174e17a705ed87f6c3df60e070b8387fec63ce0df30f858262c1d961f310b98833441a421fd10ff48387c12f209e313934c79e11620c650bff87ffc10960ceb06cd835c4175a2b59045283224703134e79c2a820d249cf0af10f668fd9c117e0d0d10a14fd9e11621fff065a824b416da0e1b040582e2c3e621ef114bd4d59e10020a7d07098b13414b60d5b06f98302c13e60e6b151585e0254cf0801053e8384c589a0e1906ad85c84181628678735828d260cf0c65053287ffc3ee60d650fb282b941bfe0bb904008936c196a20fb19138288414023a27070f8278c180208b10f66896247522307105a082e9c2f4e0bdb0fed87bec1c0e17070ffd89c9c1be6084b1dac49c9e14ca1f0b04c5822ac3e62173106688274414f208f9043c820a46dd20c850bf0837941d4a3a749d13c7f4443ea397a9913c200411620cb1053287ffc718e178104f987fcc1be6080b0f858262c11560c1b052587cc42e620d7105a88334416120889053c823e41cda36e90f668962444c20a2d18d885e9c57ca0cf10fed8389410223ed09c63c20042e820d951843828b45f0e0df313a3c262c1d96086b0f9885cc4106a0ac104e8825543fd20a690600832c43d9a258911308ea4463620ba70bd382d0417b61fdb059d82c1c2f0e0cc71943833c4112209a097c3c22c419621f6d0425835c416121ecd12c488984636217a7067887f6c160e178706638ca1c61b609ef05d185b44490d32878fb682d4411a209ef05d18921e6a8a0d8d0f6e83952610f08010fff87b347342258911308c6c4174e1fa705ed830ec158e0bc706c38af94780e0df304c5821ac2ed60c1b0f98820d41cda1f41057a829d2780f08010458832c414ca0a930fff831b413e6084b06b882c24175a0cf107368286c1c3617f3040587dac17160a6b0f9885cc4658a08350fa08274417a209ef04aa835d41c3e0c2504818278c1c2a08c306a6829cc10d920fb845887ffc15620af104968b5ec58761ee10ba88e8343e612d7b8510895ea6af71f51186d495ee3d9a297a9cbdc7f441c09297b8600832c414ca1f6d05498e6844b1222611d488c6c4174e17a70fd382d0419e22be505ed87f6c18761efb070387e1c158e0c670fb387fec160e0cc706e3826ec1b0e2cbb0be0829541b3a09910b71831241092178906a6880c41c2a396111444b2ee15261fff06368c4ec3e6230db06c5827bc2fe60ba30f688352c1b1a1ff1045682b841bc21f3316d0836bc5bea08c2989dc299415261fff063682d443ea209ef05d183634115a1f3319d64b0ee10020cb1053287ffc2f0209f305f9837cc2fe6098b060d83a2c1d560beb0b98839b413a20cad1c6d830c43d9a258918d888984140a0e6906788af94174e096f05d282f6c19220d7b07244936e528608be9c6dc7ffc1aaa3e84986dcc8743e6120db84f882cb27eb7294b1a758982a6eb70c650fff8211447d6249b102d82db41ada3151172d8b46c1be60ecb138d8c7d448292e5b840089c2c2f0224151028837cc1b16178b058d85fcc1816) (ReplayFast.packedGroup 6 0xdb10bd88364c3f26214305a4829845ff9756186ea9a582aac317c7130e82f6c2ede0ba71c245a58618ca1fff05a482984be816161863287ffc191e1f5f06df829fc19de6881055795c84723a0b51063785f3c1a720a6105a48333454ea3cb6ae30c32c43eda0a9314ce87f34185a0cef34408f26c17461ed1044982e9c2f4e1fa7043382f6c3fb60c3b051d85f1c2f0e0cc704d38391c575a3fc90761833741ca963a186588299415260a7932e0837343f9a082d06168365c2f2e09b705db8323c153e1f5f06df829fc17724421209085f3ca54256a194948224c3e2651210be382f6c154e3929056154a86180258a10be38ed5417b608c7055382e9c15862729041087f04191958a19324830ec134e0ec305618a6842f4e08670fed828ec3ef616fb30c055c863eda0ec305618310c53420d9d0bd38237419ba1fdb06638ff22fa430c010be38ed5417b60abb047d82a9c174e1f19056189ca43fb20bc106c854486443a303112185048618ca1fff05c2950842dca1ee50b9c82abc79360d3f0706829843ffe0ccd1f778e8546f7a7c219a258c57416da0d6d06f989e52a84367c105309808288430ddb071d82f6c12760aa705d38289c77616021b7e082abc3ffe0ccd1cf75bf063ffe3c9b069f83334fa0167c184008c38410960a4b06f98202c1d961ff30f8d8effc1002176d1bde8b364123234cd070c5970618ca7f011ffe98d0417d20b85053282ee44c3a21431f5683b0c1586090319d482e9c17b60c671c6088bfcee820c650fff82d2414c25cc116e197d02b9830801045882a041d0209610fcb87f9c182e37410415830ac1be617f3058d8272c6f7a5b00afa0c7ffc199a0a0d1e975dd0618ca0c930fff8294c1aae08bf070682d2414c20ccd1e9758d0614ca6e410517836e44c3a3ead076182b0c7e9227e10bd38219c17b61fdb051d8319c3ef616fb0fb69fa047ad16e4184008319414ca1fff05dc8987442863ead076182b0c67520ba70bd38219c17b61fdb051d8319c3ef616fb1c6092e04a70261810fe787b3c2e9e0cf70fa78375c1b9e0acf05e782f9c2f0a0ccd0762834e4181a0ba1043092a0297030c6505a487ffaa7030c650fff986043f9e1ecf0ba7833dc3e9e0dd706e782b3c179e0be7069c830342f0a5181ab4087ffac3031f6d044c9fa06642236c8af40c300419621f61047083642ad030ccd31408f6245ea65a81860d8fefc1c354a818bc0897241aca2f52b140c31941aca1f651968897242eb60adb06f98382c1316094b196256206101a29f2b440c32c415261fcd0416833bc17463a9abf80c29941d72299cb780c32c415261f45046285dbc174634b0bd80ce68415855b019c4f85db2d6030ba304498e2c41bf15301840087cc452ca1730be80dd8043ffd5d018f8d8256cf2014d01853282f9457ca0e851ef487eeaf20332fd070956406107634d919fc5240618020b351d588328450014101855d826ec17b60c3b06ed8feb2ec030e0d15755580618ca17c50581838caf4036c01052d8356c16b60df306058382c13e60bcb0fc58b07ad803176d07098284c1c460d5d05918218c123237f50bfb8817c3e621731040782d4413a23ff506fc49ffe6bd20d069dffc5e847ce92bff84c18d7fa67ff176d064982c6c2eb63bde9affc284444ea0d589cffc2994102a24811a5a825627dff0a650bf28920442320c389d7fc2c6c1be6378c997fc21f45fdd22ff9c728319279ff0d3904f24b3fe116220db0f98493fe190e09870ba382a9c1d860a830592830446f5217749dbfc20042eda098b0fa5820ac3e620c590560831743e51297f855d82eec17b6093b0be38319c1b4e21df18e84a9fe663a387f05ed82aec154e209d160c8c74270ff17bb0633882746cea31d09fdfc37cc1016084b05c58cb12777f0c65069c8b8fa677f0a6506338359c17b6093b04c3829ec537f2be5070a4c6fe2eda08ed06318c8b25d7f0c93191f887141b7a0a1307098bcfc18c60d2306a985d6c11b60df304058262c3fe632c4979fc5db41926084b05258252c1be6080b07058296c3e360adb05098384c627f0d2313ef484fe14ca0a831d0f4b8fe18ca1f2512ef498fe14ca0a250751827e2647f176d1f778871467be0d1d05918384a707f0b5b101f8382c3f15203f9dd68b4b27fbf0a650f7987bf4162527df85918ef7e1aa60c63068e4cf7e2eda1fbd06de834725bbf091f17a8837ba4bbf09e512e4836ac4262396c90efc7db416fa24de976fc5f1c18ce2481116f4eb7e14ca1fe516f28af9245bf1f6d066183b0c167a24df867e8367271bf17c704138289c17b60c3b049d82aec10f63b5f871d8827256bf1f6d054982f6444be215f07618c9bc1ab23b890fae8b86242bf0a65040a8f2d25cbf0a65112f8330c2fca0815050a8993244bf0aa706d382f6c12760ddb0bdd82eec4139305f98cf8299240bf0c93076582f2c1be60c0b0bad8356c1c260a1307318358c1aa6092316264e67e14ca241f05494c67e2fca0815050a8eb941721369f840085db411921ee70b6b8383c161e0a8f05c78393c5e3d389f870c8b3641ad20d1c904fc24f41a393f1f84838f1925e3f30e104258292c1c960df304058302c1d96086b0ff987c6c6f7a0919070c8a87c1a3a276f1d464d87e7cda396a930fcc4642f8d3a1f85128a752543f08011c6685db2443f098b07658b07e1c32232f048c4907e15e608f304e94a07e14ca0e1504fc8341418f12fef95d78f4b26fdf1f0b04c589c6277df0c65064985f141aa608db1e568202c3e3637bc9cf7c89942eda2ea51e6c8fbbe16361f1b044d837cc10160e0b04c58292c141632c49677c7db41bb60e3b05ed824ec154e0a2706ce87df411060ec293b7c20042eda0bcb07358386412320d3d04e0830d24adf08b10fff8262c1836096d0f9885cc42ea227909337c22c43e6232c51dca4c9be2ff61ffb05ed87f6c1bb617bb075d8827250df2fd106324c1be11620c6506498354c165a09b30bf882792575f08b106328324c3ffe0ecb04e58372c17960df30bf98202c1816)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9050ff7833a41d4a1f1916f4885928d931fff071692322b5930c930fb785ee4bb120ce935c487fba85930c65064985f141d8a0d5313b082acc96e164c986498816416060d5306d989d8291930b030691838caa1930d0305818cffc96e17f498400831943ffe0861053082e8486921f7306b287d9415ca1ee506ff8353c19fe39d8a1a4c200418ca176d0649977c42f0208c9066482b241d9209c904f387b5c141e0d0f04c78313c3dda17ed067b8353c2dee170f12c2829147b120c1b050d8386c1a360df30bf98202c1c16084b071582aac19d6085b0bad8222c18560cab0fcd85b6c17160bab3184825942eca0d3904fb9e22414f26a8904de9762419d21ff735c4c3014140a0e6305e887f8c1aa628912b005762614ca0a930f8c823ec19f60afb05ed87f6c187617bb0f7d8201c1c0e17c7063382c1c3e4e0d8704d38af94153267713898838544f9a35c0b544c22c419260e1305098228c1d260b03042c837841ae20cd1059885f4417a21f62bc44c299417ee26e90fa8824c457920c05048887fdc19d20ea517328859417b608fb0f8c826f443be0a1306138218c14763f1eb184c22c418ca0c933d048354ca2120bf7137483b1453b21f5104f28366410ea26cd06b85442619260a7925b88228c1cc609b305598384c3fee7971067492822f4130c65058185f1417314a0984588319414ca0c930fff826f42faa1f19047d82bec17b60c3b0bdd8361c57ca7bf1070a85c946b9a09e5055882eb42f8a0cd125b88354c16620ab30b8485fd2f7e308b1065882994158a0c2506cc833c41bc20b0906b8577c618ca1fff04f987fcc1be6080b060d8296c149608db05b6835b4bde23b9106ff8291440a95ef197a982cfadde30801075b8223c2ebe2123060d8218417423cc8b578c2184174217812978c27cc3fe60df304058306c149608db10c55d3c62ebe7d70aa78c25dca2e164f1900a8eb84118578f1863285e14517168f1853283494626170f185498376c10760bdb061d82d9c1cce09d3053282894766167718fb687e8c44321fa30bd18360a96e3176d05098304c40aa1f9d04515f5c61d6e088f075f821fc12fe21231812824fa8ae35ab139385e5c61002176d056483b2415b209f6a8b8c200411620c51052885edc196e0d313b38c262c17160df3040585d6c1c367ad0b538c2f6c11f61f18b938c20043ffe3a151aca85cc43e627db104188212c2f020df307608306c106a178d06b6521c63eda0ba306d488ec4162540718bb687ffc155a0d5506b68306c1c360df30405827ac1bd60a6b19a885c3471b617dd051a50ec612967db18b9895ac43e616db187628eefa9b6309f30ff9956c61be6080b060d8292c11b629f2b4d8c5b441a1149b18f66958c2e3631f090b98546c644be0ec2b0d8c5db465fa36992e808284c1c3276b186ae8827aad63080104588eeb4545a0d70ad58c7ffc13160b8b06f98202c1096359aa158c7b34c8a17cb192218aa72b9630c83157a5b2c63eda08930f898368c4c4164b18bfd87fec17b61fdb063385e9c7cc170b19f4887db2a1632be53798582c619620a650fd28369459316f318658829941526533106f285e94174a09d3067882a8c1d063130a998c32c414ca0a93070a83894124a0cf11aac8274aaa630a65054982e8ce2620e1520988289449d171318658829941bca3a98a098c32c414ca0a93070a83094144a3ca4ab18cea44e4616631860087db43e3208990b7482ba475a17231b81891342a4630801045882a041d020e61073887c5c3f2e60310f7e910c690620cb52c18c7b34752244d0a418c2a5ce0630d0d1c6f8a9fac0630be70f669af42ffa31fff0556835541ada34c104fa55f462eb608db06f98202c3e362fb6b5e8c7db493a21f7d04be836742f8e0827051382f6c1876093b055d821ec1c7661d1054b9a7461a1a209ca4e8d91441a1a51d1854b987463ffe0ccd2d689eb442eb608db06f98202c10d61f1b21685eb4665a25cd0ad68c306c1c360df3040582c6c14d642d19bde9f346572a36f2ae68c324c3ffe0b6d147c835b2a9a308012ba887ffa89a37b5106008c2847b623f49046182e9cd0a20bdb06338f5a4175221a905a05dd4614c20aceaba8c33341742086113345ed4618021f6d05499794498a20bdb0be38fd242f4e08670fed828ec3ef60cc70f9385bec1132391d056e8360c18d20aa3059987f0410420d8caf28c299415262929074187c4c7e9217c7041382f6c187608fb04c3821ec1cce089904e98296410e629bea628c2e9c88a20aa304495914688425f90a228c7db411f6172716e45a1463eda29a106ce8219c117a0a3b3fc8c5bec3e315f91865882a4cf52256913f80839143e8a0cc5048b838dc141e171f074f82e7c14be4991064f9d644ad4216cebac8c31943ffe0b49066682984a32159918fff83334a321499184c1828445de95191863287ffc1c1a7d01134587b946f7a344b1ec455a4615261ed331d097182f5230a9323089a8443eda0a93278887d4c2d9e6091053c962842f8e1fc73e9082f6c3fb608fb05538329c3e320ac3045e8390ac12355610bb782e8c723a3569044953c46c742261d10a18fab41d860ac319d482e9c2f4e1fa7043382f6c3fb60c3b051d85eec18ce1f3b0fbd82c1c137616fb15f28c1a43f2261111c8e98602c2230c0104679d8442f820bc10f6888562ec231f6d07088f1b46a89461185f482a4cf0226a118f6998e8419de0ba3044982e9c3f4e086705ed830ec147617c704d385becc2c1781186329004414be0daf1ffe8850c2e727740a008c200411620c650fff90b8419020a810740835842ec20a7107388245c3f2e0e0104d887f9cc742261d10a18fab42e720a97076182b0c199a0a6105a4821141c1a090305c18cea46fde3cb705d3837cc19a20bdb06758322c18ce0bf504058e3041b5a0a2b1df789ab285c30c650fff903842dca1739075782cbc3e5e16f70beb85cbc42860caf0666829841c1a260aa070c22c418ca0c930fff9d5841c8a094506a282d142e8a0a3706078347c133e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7985b642820043ffe4185050785c7c1c1a6af0a0c2d9a14122a08970f9b82c3c14c25685aa8287b3acd0b08010fff8383414c2086105d094bc42f0208c904f387b5c1a1e5f04b642c20042eda1fff33828232419920ac904f387b5c141e0d0f0b7b83834ee0a6f052f82d541419ed6f05863285ce43fd1770587659c7e41b956705840085db43ffe5305068a82c541c1a258ea982d94143fae08af0b9787bdc102e51910ba7954163dfa49b0b282c7ffc181a268b28c89f362d20b7c210fff5241650922a7520825441614ca3a4d1e4a5041618ca1fff29f499164d00a0abf049f832dc1abe170f059f822fc152e0a450fb98e854e80a0df318ae8905463ea33deba02c212c1636175b19ef8a7cc7cd22394b402c200411620c650fff96fe413020d810628831c42f6e09770fbb87dcc148a7bf99c5c8ab52b7f30c65064987ffcbdf20c5306ab837fc3ee65df985228815414b6095b05ad837cc10160e0b04258386c3f163014b8fcc37cc1016084b0bad8386c43155ef98458831943ffe5af9073887e5c11ae1f73168256be6100208b1063285db419261fff3a789a6e4170208c9066483b24139209e705078263c1a021f010f7685fb41a9e16f70fb9829144b0a45b91ec48306c14360e1b06f985fcc10160a8b0425833ac10b6175b0445830ac19561f9b0b6d82e2c14d61f310b989a1e4137a5679066882ac4178a0de1042c82c0c1aa64b7107318298c1861567984588319414ca0c93076287d4411f246c906b887f8c1aa61f0905e8920e43fee0b830bc1827dc19d20ea5353888932d0f308b106498384c14260e3523dc8348c3ea26bb906a98b6e41ae20eb52adc51ee618ca08a30be29aa22d77308b106328324c1d8a0d230fa8821641aa62db906b8826d4ab730ab30b8482fd28b730c65067b85ce457ed69b98400831942eda1fff2b5c83454162a0a3f041a87dcc148a398eab5cc31942eda0c930fff934e42ffa1ffd0401833fc1d5e1f730522972e6742a0801205c9d2e61be6098b120a85cc4189617f30575982e42f0238551349582e61b2a266aa05cc20041516084b067596ce42f020d9504f08e08c6cd63954ad9cc22c43ffe175506fa87bd415120d7106f0824b47c260b6ca69cc200418ca176d134590964175e4039047282b941cca0b651e4c85e14bbe25e399ec48306c14360e1b1a25837cc2fe6080b0bad830ac3f3616db261c823b41a060c5d19a898b6418b14c398bb687ffc1a3a1f230bee82f7490720e2d2b00520e619261fff06a9836b4421940398400831942eda59913e6c835943eca1ee5196898a044b92175b0fad8236c19b60df30bf98202c1816098b0fa5820ac10d6315d049587f2c2e627ad9068e82d54107a0bdd041a836546fde17810f94837841c420d990b6c83262f5b308010bb6823b41a0633511dbf98b662eaa09e10bc05f3661162176d064987ffc742a45711ec48306c14360e1b1a25837cc2fe6080b05458212c19d6085b0bad8276c11161f6b0fcd85b6c17160a6b0f9885cc4658a7e590476826541a0633511c2a85d5413c217511f2a94aa41aea0d710b7a838b43e120bd106a985d8c2f657e59840085db419261fff068e87c8c16aa0bdd041a836542f02266f0710958047ac217f4a12cc31943ffe1f7305228cf7c71722315164a5916611620c650bb68324c3ffe0e4504a285d141c2e0d17051b824dc181e0e0f068f82c7c133e085f06d885ec41b261f93072f82cbc113e1f73052292c641be609f3067582c6c67be2fb905b6906641ab60c0b07358d2e4c3332ee5068e506661c260a132a4c85db4b9320d031a5c8357418d60e6b0bf98302c11160c2b0bc5821643e6209e10668572662eda0d1d04518a4945dc95499840085db416462ad5068e823442ef22ee5061e82d542f020c6b073585fcc18160c2b0bc585cc41c420df505da836d410b14b198400831942ffe1fff04c5820ac1356086b060d85e6c14b61f310b9888cc469720b6d06b6834e42e720a2d0bd782b3c155a47e904de8cf7c1b7a171b044d85fcc1c160e8b057582e6c14161f832a0c830c416420e2106fa82ad4106954198400830043fa2396d0bc082dbc2e8209e1056082164120677e9387882d0415d25d88bbf4c29942f4a0a43327851fa61c260e35045185ed43f6a1779042c54fa610020c010458831942eda1f6d064987ffcdf520e4506a282d141c2e0d17051b824dc181e0e0f068f82c7c133e085f0bd887e4c1cbe0b2f044f9dd443ee60a450430829841742178104f982fcc14160df30bf98382c1356086b060d8296c2e160acb075582bac18b6089b119882db41ada33df069c832b4155a0e13050985ebc3e220e230431941a41a3a1f630fb482e74132a0b230bfc830143faa0b6f04e88255484d20ae90b74836742f8e1fc706138289c17b61fdb051d824ec1a0e0ec70483838ec1a9a0b4d063c82d043e1a09a906fc509a6bb1221df0be38209c184e0bdb061d828ec1a0e087b07338241ce2622be51c32541a62eda0c3d05aa87f54156a0df4b7d4c200411620c650bb687ffcf6520c81054083a0412c20d610bb0839c43f2e0d57070085c0413620bb1046b82a5c3fce1f7305229ff4485527ad10bad87d6c11b60df30bf98202c2ed60a5b057587c6c67be0a13295483474187a0b55116054aa6132a0d03073a50aa618360a1b070d837cc2fe6080b054582c6c11161f6b0fcd82e2c12b633df07098284cce520cd1286482cc41cea0c3104ca8c4e2ce530b2306918cffaf65308010458831943ffe6ef128948314414a217b704bb87ddc196e1f73052282cc48a53098b05c5837cc1016175b070d97342a253080104588319414ca176d064987ffcfe920915068a82c542e2a091d044b87cdc161e171f056f85f7c11020bed051f87cbc1abe0a610fb9829143d9e25851ec48306c14360e1b068d837cc2fe6080b070582c2c10960ccb0f9582aac19d6175b0fb587e6c2db60a6b05d587f54137a64c92164827941a721faf0fb496b248d920d5313b0836b4156609f5048887c442e12) (ReplayFast.packedGroup 6 0xc650f728cb44c502175b0477837cc3d9a0ba304c58224c3e6217a705a887f6c198e0e8ca67ac319414ca32f529789d5d4eeea1ee5196898a042eb608ef06f987b341746082506548262c86e977758f668f62414ca0e1b2d408202c11de0b8b05d182094195243758f988224c16a217a7145882fe2eaeb0c65053285e141b0a08ef040f82e8c104a0ca90f668278c11260ba70bd38219c17b61fdb051d82b1c160e16fb04a687be4160a0b18b93ac3194c42a54b5047282b941cca0b6506c282114bb6a550511ac8333c1746707514a193292e0eb0a650412832c414ca0a930f668a954636208931a648af94174e17a70fd382f6c3fb60c3b070382c1c2ece0d872d5a576d619620a65054987bf4e1622359066785f1c104e0c2705d182f6c18760a3b06838261c174e0b67043d8399c120e2be5215a82094b56b0e1530588269413a60cf107419a3c2856b0a932652884fc13a60ae30f6685c4aa96b0c650bb68324c3ffe595505b985dcc1aca1f650f7291f549a6a09bd0f7e9ab54eaaa17fd04018300c19da1fcf1b0f96d5413e60df304158b20cc1721f9906f08dfba9a6b0c933d6a8354c40b6628112e49d5542eb61f5b046d837cc2fe6080b0435824ac3e3649b1040085db42e9e08cf0f6682e8cc8a20893152a8c6c41a1a0ba70bd387e9c57ca0dcf05ed87f6c18767ad907038319c3ece0b0706c383474aa621fdd041e82f743e9e08350b6c8365416221780a3eac300414ca1f6d064987ffc18da0999356a9eb541aa6205b314085d6c1be6098b0f9885cc416a209d12a828233c3d9a0ba304128ea4411265fe5152a8c6c4174e17a70fd3992c4ff297ad5aa828b4dc3f9d6ad5845885db4192609bd0f7e9d5542ffa0803067687f3cb6aa09f305f987fcc1be617f304058262c3e960ecb1641982e415d60a4b0f9885cc4123208a90fa8835c4111224aaadaac200454060919070c88cbc2f160c0b0735828d41c6a17211d755d55619260d5312e485d6c1be6315cacaace8549d2a79952d8a991149caa09bd0f7e87f3c4d166904a72ad54143f9e1ecd0600829943eda1fff06368f6241c365a8104058233c17160ba30412893643e621731044997f94752231b1325882d4413a20ba70bd387e9cff2b2be505ed87f6c18761efb070382b1c178e0b0706c383a64503e0bf904fc83854b96217a9063c982c4134a0d9d05a0821b43daa0d4cbccadae941a1a6e950fe78c50c137a619598ae88e541be62a3705c55ba563dfa7030a74ac31942eda0c930fff82fa48e2a6ba5065a93c54137a239506c582e2c2f1617f304058302c3f561feb070d839ac16da0e35130585ff418060ced04c983abc2f2a0b2d0b9c8ad329e2b0c651f7b85ce41d5e260aa38ac982ce22a5b1586868260ca3621fff04de9c2c4472a17c7041382e2c17b60c3b040585d1c1a8e0e1b045a82db4145a21b4b88ac22c43ffe0b3f3d0a826f462ba239506f982e2c1096080b070d8b54af42b0c651f7b97f9416720a6eb90ac260c14220cf4b10ac200418ca176d066482b24131e1eed2f8282fa4108a20370b9c82ce42dee09f73ef29dc14143209bd2ff2c7b3454aa31b111308af94174e17a70fd382f6c3fb60c3b063387d9c2ece0d8737985f7962e1e0d0d04c1828445cbe0a4306218ad7c6f5609bd050c8b20c746e0dcaa8f2c5db419260a1d070e8294c1aae175704bb82ddc1c9e0a5f041f836bcaf4a0be9169b826f4e16217c70fe38209c184e0bdb0fed830ec14760d0704c38231c138e1f070473821ec1cce090715f297d9610020cb105329b99413e60df30f858262c1d96086b0f9885cc412320e19071a82d44158209d10414830a448d20a69074a8334417460af106fc82fe419e20c7906f28c4ec12260e84b732c200454060919070c828a448d2178104b4954c412dd4a65863285db419261fff35d2828741c3a0c5305298355c2eae097705bb8393c14be083f06d7822fc1c1a67a52bd282fa4108a1739169b8e8549a8957a5aa82828bacf4b0801043082e845ea61780b5d2c200418ca1fff24e2823941cca0b65275283914122e0e37050785c7c1d3e0b9f064f85cbc1c1a1785042289a2ca5e259252f52c218417421780a752c31943ffe4ca5046487b9c2dae0e0f058782a3c171e1ef70f8785e14108a6685070691492994b5a25153a95296116258a50438831c4a9e158a5863285e14108a5725067387b5c126e1f3706db821dc3fae4525055b55c96924a5b2505cb8237c81895b25be92824541a1e0b1f0f6f822bc8a4a0b5ebe92d449413ce0d17044b8315c102e0e972292c9a2ca5e259258400978e42ed949258458829c4a4615125b22295a14cb0a6e252a8287f3adc4b08010bb689a2ca5e255050ba7833dcbc715a25aae287ffca04a0a0d2ee2821841742542535e2910941cc21f17232255096122a089727e251096904a668505af83a5c9f894825868b82c7c8b0950258673824dc3e6e0db7043b99a14156d4fc586328211410c20ba12ee29af14db8a6444b5e2c20042eda0c93040e8307412a61f9736a257716132e6ef0b6e2d5a148b0a464533425571618ca0851057385cdc108a69c5aa828375a938b0801045887ffc8d8a0c510528821c418e217b7065b82cc41c1a4528a362c22c419261fff3fa282f342f9a099705cb836dc111e0a8f074f85d7c11be0ebf049f825b41c1a0c1b3778837cc1636344b1bde90316aa0a0bcebfa2c20042eda0c930fff92514103a0c1d0bfe87ff4100609530fcb83abc167e0e0d2e5c8218417426d45af7885e029a8b09bd150188e541232178b05148302c6c9e2866a4a2c22c43ffe6a450730829c419ce1ee7048b87c5c152e0e0d29189191614c20be70f7e960c2d48b704505af82adc113e0d5f0b87832bc3e1e0c9f074b9111414c26445aa828373a888b2a750632954141b9e17391bad5c11611620c933cc283914128a0d4505a285d141a2e093706078383c1a3e0b1f06d885ec41b261f9305979161418ca658505f485ce469fa09bd115659616aa0a0acea2c2d5414eea1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b06058382c10960e2b067585d6c1a160cab0fb58266c2db60b8b053585cac175617310f988274416a208b1053287ffcd00a0999221e82fdc3ea20be106b882f44175a1f090b8487fdcf47a0835271e839d41aea16f50716884343db208630ff1827dc11f20ea5067482b149a025104a71ec324c2ffe170306198348c11f17a3d86328324c2ffe0bd50bfa827d41d6a0ab5118c8354c15661783060987ce416f209e4a21ec2994104a0ca9368e5a0f614ca52dd065a9dc144b0a0a1905098384c19ee680504cc8f62418360a1b070d8246c1a360df30bf98202c18160e0b0425838ac2eb61f9b05c585cac175617310f989077417ee08a30412832a41ba628b4a0eec22c418ca0c930bff8348c3ea20b7906a9835c413660ab30b8482794e5bb1ed90f9c54b76e062170eb16ec31942eda0c930fff959742ffa1ffd04018315c3dbe0cff0fb982914742a575d11ca85e2c18160e6b051a838d4df5a7031059f55d7610027031059f9d2e41516084b067596574eaba080b05c5829ac106a17551c118e152eabb08b10fff823ac1c363553063a56576100208b10fff82f541b2a0df50bc0834441c420d710b98824b46eb1565d863292874fe3a0ae5073282d941b0a0845052289034f1e20e3f066b9c0c4157e5df113458f62418360a1b070d837cc2fe6080b04258216c2eb61f6b0b6d829ac1d360a650bb687db42ffe4d3920388209419523b5511aa8e2d4d53a7e9d073e8377416aa0bdd0bee83674106a48390fd18320c1d2a0dd304ee882d417b60e26bf4ec5db411da179d0fce8217466a21763063a838cc2dea4838b54ec20041162176d0fb68324c15261fff0496838b41ae22b5906a985e0419660d9504e9820d41d060b55171a83474173a0d9cbf8ec319414ca1fff268e87dcc3dca32d1071f8335c6eb662810bad824bc17de0df338188262cec3a4104b68ec8d54b4394d1d9d0a89bd46f7a33df071f8335c125e0a65381890414157e3d89070d96a0410160bef05c59d876104a0ca90f9888d5416a25a1d85fc85e8c51694a1da00e940b418ca0ae505228335ce0620abf260ecf6244d16344aaa0ec31942eda0c930fff826f4803a6bed04f38315ccfda0cd6a00ec31942eda0c930fff8343c3dbe0e3f33f6c7dcc8fdb0a451d0a8bafc50e96bed8400831942eda1fff3bd69e3c4ceda0cc905648263c1a021f010f768353c17ee1f733e1685c3cee0a0a19067b8877c2f8e082705ed830ec16ce087b0733832c419260a932896904142e1e3d8912c289a1418360e1b05098384c146a0df304058388c1a460d55054585d6c17160d530b98832cc1cc609d3061883a0c1612576db478833c2cedb1fff29b6900b4742a239518ae8f1441715536d8400831942eda0c930fff833b413da1793067f82bbc3ee621c5175292934742a0a13070988e5462ba5a8106c5837cc1ada17f305558216c62a20cab0fd5828d41c6a0b8d0fb19feb43f9e5b5504b285d94d0da0d950bc087f442e420c05073c82862d0db08010bca8a31413820a190ffc87de2ff5b6fad289682cfadf5b080106ca8b93aef5b0c650bb68324c3ffe0a793cd68307419da0993067f87dcc148a3a1511ca8362c3f1617f3070587e6c16b6382cbcd6c200418ca0a650bb682a4c3ffe712d27968332415920d010f768353c3fee1f7305229f0b4820a170f04129dc144b0a0a1905098384c19ee0e6307118877c645a17c704138309cc25a0dd305ed830ec14760d07043d8399c120e60b104e953cb6e05a21df0be38209c184e0bdb061d828ec1a0e087b07338241c18f2512d0658829941526612d208283794195216f90f7c85b442f46289cb896d5734c259512d86869ff32c25b08010632829942eda582d066482b241a021eed06a782914f85a170f24829dc14104a0a192be6833daf85b0c65065a83434ff9a7acd067b8e75cfbca782d8b9c85bdab05b5fcd06869ff34e05b240d2816d00b4c05b3a1530ca500b6879a0c64bfe6ce37c43bd5fcd853292414104a73cd2be6c877c2f8e082705ed830ec130e087b14df5cf3618ca240d3ee690f361aca634cbee6ce85462ba0df3058d9a414cd9955cd853285c941bca0be506d283a94134a754d12069eb34c69a3a1518ae837cc163669053e6699b36157e3c7506e75eb3610020c650bb6834043dda0cf704fb82ce473ad7ccd865882a4c3ffe634d1d0a88e541b160b8b0bf98202c3fd60e1b05b6828b4f69a09d306338359c17b6093b073d829ec19e20c1134d85ed3619620dd3109f82cb416ce0af110d658d3618ca1fff05b985dcc3eca1ee53aaa5d53619620a9310ef85f1c104e0bdb061d85fec16ce087b06fd8399c19e20e9904e996934427e4904ab26c5f8cb899664d84588212c53822bc8ad26c204477116a4d97428219a949b1fff05b68e854b501624d863285e141b0a0d6eae26c30041962450d072087d8419c209e7062b921344c1617e6a426c2fa43dfa668d24c68319414ca1ecd152a8a50cc9622261074b85e9ca5e23d890fed8386c160e080b05c59d6342f0a0a170412832a41cb1758d853296a043e620a1705a882e8c104a300ca4c6c319414ca0ae50f7298a04142e1ecd152a82094195264b1072c59a3618ca176d0fb685ffc3ffe0817268682dcc2ee60d650fb282b943dca32d1314089724eaaa175b046d8285c1be6080b0f668a9541746098b043582a6c11261f310bd382d443fb6092714a183a5cf5b20e7d06ee87f741b3a083506d483a5442b209dca686ca50c94c9750d85328209419520958a286c30043eda72750f8a82254192a0a95068787b7c3f021f1d2b0687bf44c1609ceab06c3194e41a09cf1bad946442e7232f504575c83618ca4cf5045797fd411ca0ae5073282d942f0a4ca504778343417461ecd1cd09ec0411260ec305d382a0c17b641f4affac319415264ef535d2834343d9a39a13d8083b0c150641f505ed85dec11f60ba7044987c4c17461fb304f1823bc18d209d3040f83b1416323bbf043785f6449fe33bea0fac2a4c158e0c671a748274a9deb) (ReplayFast.packedGroup 6 0xc1eb3a9c7b3411261f1305d18278c2dde0c1f31408e854b502396d04c59b54e1be64d53842585d6c53e55553863287b9412ca176504728e8543d9a08930f898388c1746086304f185bbc183e396d04c58362c1be617f3042582aac195609051ccc82be2c4a75c5332298982c105d5c539305838bad8a70a8f074f826fc18fe57e2b229c32c4152667130478839143e8a08c5058b834dc141e090f0b8f87c7c1d3e0b9f2dc98257ca7261efd3ec956e4e18ca1fff0fb99898cc9c55393853285f8c3de65d92bec9c982c2d9d5d9386329e64c8d267e930b6782114cec66692bcc9c262c17160df304058212c2eb60e1b2c4090ac2fd270c65234997c4cc526176f0bc299a4e742a2394a349c319415ca1ee5314087cc416a21ecd378058a4e18ca5f130bb785e146b2a1f311d0a8beb411a25a8104258252c70aa0df30705820d42f560adb3d689d28abe270ba3125a832a494ca0d0d215859c4e18021f6d2bf1823241b920bc90fe48383c161e0a8f074782e3c18ca1fff2b09835cc3ee60d65057287b9465a2628131a682d3c2eb617f704de837cc3d9a098b10069ac02ac270a653209826f4cec66263057b82d3c16321ef33109c23ec2df60bdb051d8319c10ce0a930f6689282c82764e305a7980b418ca178506c2821142fee2449057b82e8c7fbe1efd0433888c4163157e3863282994cdc60dcd05cb836dc111e175f046f83afc42460c1b070d837cc101609f3058d82e2c14d67ee31a258f654127e0845052282f3cf586097ebf71c2994404633df05e7825fc3de65504b371c3194f8c6179705db8323c153e1f5f066f836fcfec66ce32e71c2b9480596ce3b0719938cd1c6260b0be75938e18ca176d064991fb43ffd68e38532835fc3de61efd21585838e1a1a4c1d069f5fd8e14ca09bd3131835fc3de64b6333b1c3194108a37bd1bad87b944de94b63863285f3cecc61ecd3228834341a7e52f113458f6241c36080b05c59398c11ca0e6505b285e14b24a0cef055782e8c19526a4d04495398eb5025262bb31c319415ca1ee5196898a042eb60df30f668262ca4c7200d34405898e18ca0a453e515f18e1002176d223183454162a0d1f056f8b8da88c70c0106588319414ca762306a08394412a21ed7049b821dcbb4608e505728399416ca1785042282914106e0bd7047b87bcc749229432a9195292bb47502d063282994137a7ca3047b87bcc3d9a76a30f728e8544dea37bd05eb8a50c156e49c51ec496a04dc4576a39bad82f5cca46294306f982adc1316086b060d94bc42e6264a30f985f28e18ca1fff0fb989bd467bd74a38bb682174518964a38400832d44d1633df047b99c8c2f021fd10590830dc106a09e30f6683a543e26269b147459c8e10020c650bb683b043e8208d1041a820dc3fba0d1d1ec485e743eca3b7f0feb9548e3d9a4e22b291c29941636175b19ef8cb4411ee1ef314a187b34156e798528c09b88e106e4e2386549ac02ec4708b106328324c3ffe58fd04a283514168a1745068b8303c163e099f06d885ec41b261f933fe1835cc3ee60ae50f728397caa0a0acf124d8b70c137a5b54bfe1c319414ca47c30422829141cbe1ef332c251f0e3ffe5ac3044f89d0c18ca0a652f619a70c159e0d0d24e1826f414fa2dc3072f85ce43de60b2f2ce1c260ca36169c3a0e19270e7b2a1fff06359db0c14d541c384de947f4e0615ec38fff8362c171676c38bf98202c3fd60e1b193a5eb0e3de66e94ad61c32d418ca0a652ea18397c3de66a4532c29930c137a2ffd059c97f942f5d64c3b2c28319496865b550b9c82ce4165e17af2ff29c2c42f8e1fc7041382f6c3fb60c3b04c382d9c11ce087b0733942c2968709f30505837cc1c16086b044d9f342ba8717e3212182b3c14fa42030bb687ffc62ba2a0306f982c6c10b6344b06b69490c11da34b907358302c2f160d5b0b988284c1c261f8d06ae87d8c100a0a18a921c5db47e4a0d1ca121c20042ffe1fff05f4947f4d90609bd19ef87ef41636171b044d8ab541be617f3070582d4413160d2b04d5821ac18360e8b04958282c2e62233106b682744155a4905221e8266416de1f391cb685fbc18620a210baa834841c4208350f6c83a5417064a8306ed85f6c1076281905ed87f6c187609e905f182a9c3e0e0e67162083a1295070c0105a082aa42fc2089906108dc6c19f56c83853285db43ffe420318ae837cc1c560b1b042d8d12c1ada0aad248282664c80621df0be38309c17b60a3b06838241cd20608ed1a5c839ac1816178b06ad87cc414260e1305a887d8c1c460b230bfc82dbc18f2082504fc5a40e1002176d0bff83474418a34c50535839ac415e0a1304058302c1ac60c3d0595836ac2f162745119885cc41c4272dca101c5db413e60a0b06f98382c10d6089b2ffe5900e2eda1fff18ae837cc1c560b1b042d8d12c1ada0aad37fe97ff669722fbcb7fec20042eda17ff0535839ac10160c0b0595836ac2f160d5b119885cc43e620a13070987ce416a2443d05b78e5b416461f6313a2882bc187a0e210f6c547f618ca248106338399c17b60c3b047d820ec104e21df1c8e87c6448620899331882dbc623a0b2f0bd785fbc1a7209e504d5836ac1be6080b04f982e2c72d958fd853285db4c77a0d730bf282054142a1ef312408eb9418ce0e6706b382f6c1876093b047d820ec104e0a7b3f3e8e8548cfa0c1d062b87b7c19fe69d1059f9a014b2fa5bbd0fe7565f614fa23950bc58302c1cd60a3537d6838d2fcfb0c65052289034f1e20e3f066b8877c7239467d9d0a89bd498fa627d04f38343cd3a2170eb13ed865467be0e3f066b9a744157d4c7d865a9dc14c0fa690528c890964137a0e3f066b824bc48624d38b03ec20042eda0cc905648279c1a1e0d4f35de8286419ee68052ddec877c48616bbd84de829f419ee24312d7c58ef610020c650bb687ffcac9a541d316e8332415920ec904e48279c1a1e098f068087bb41a9e1f7305229a0f414fa0cf7381885c3c4b0a3d89060d8286c1c36091b068d837cc2fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cc92daa5ebae100208b106588319414ca1fff045f992ac137a70b10be387f1c104e0bdb0fed830ec1cf6098705b38239c10f60e6715f2972ace9965b5528f287d9413e61ff304cc837cc1016098b0fa583b2c18360a4b0f988246416a20ac104548d5ec1ae20b0905d6833c41cda0e2504088c76292d749253ee55c5aefe560c64a8b5c270c16ae7dcaa0b5d59acd4d609c305ab835dc3fbe5a6aab35c398415ce08970bab969aeee565acab535c22c414c2426b063883434a9e1426b8bb68324c1a1a70ab050e8370c3f860c5306ab82bb418ca08450400822c419620c653255826f4e16217430be387f1c104e0c2705ed87f6c18760a3b0bfd8341c130e08c704e382d9c3e0e08e7043d837ec1cce090715f2972acb6aa74cb28f297d9413e61ff30fb2837cc1016098b0fa583b2c14961f31048c820a4158208a937988d5ec1d320d7106ac82c2446815cab863287b9416724a653798825bac9570c651e9787b9416724a652ff2825bae15708012c159f72c1d0251d0bf95df4044d161ee51bde98c2aee5743cb2b95c27cc3fe60df304058306c149608db109196202a6570851067382ddcfa570a613ee5574aef962097d38588b3bc2f8e20a534e8514ae3dca17391d0a96c541b5d492bb4e88373ae2572a753ee5544ae2f7626b5043d504ae740208fb067d82bec5f020bdb0fed830ec1bb617c70ffd826ec5a014a2b847d82bec17b60c3b0be38a8c2f8575e8114bf83a5ad8575ea50400530ae2ffe490b0fea839f41536510b074d560ae132e0eb7043f9bbc4c8a5502b86328375c14c23cb70b9c85f5c1a1a59c2bbe5c5db41926081d04a982e7c3f9e0a612b2652f2e11620a71048b948c2c797260b21e5ceffc10017dcb8fff83334d5e56dcb853285ffc177209b906175972e1526093504238291c1c8e0bdb061d828ec18ce09a704338b7b2bd9709cd1ff65bb2e161a0a653b65c2ee4b5e556cb853283854110a35e904c356b2e54ea260ab565c29942ffe084f0f7982d3ac5970a650bff82ee42efd5ccb853285ffc17721efeba65c7ffc199a2a751d0a96d52f1970a65055c9f52ad19717910fc882cd42e6a17c111365032e1d862be534e885e443f224d4b06c155d2e18ce0e6705ed830ec108e08273ca552d2e142266f2b9a5c7ffc199a7622b1a5c7ffc159a4a4abea5caf943f22179126a5c3004196217e104088b3041681794b85868eac2b2970d63102e8284a929708b1064987ffc175a37d0a0a5c354c12460d1caf25d762c65fa1f1b044d8202c1c160a4b05059e62ab497176d189f8324a94973eef34c55c92e3ffe0c0d055f5892e19261fff05b68a0441ad96c4b847e87d0c1a860b4306be88c328897248106338399c17b60c3b047d8209c7239604b84c585e2c3f1637f506f98302c1c160b1b05e582d6c65fa788aadc5c5eec10f60a7b05ed830ec12760aa704138d932bb17588b1c1f92a2c16360e1306f983b2ccd15798b8fff87d34fb61698b997e92a2a931708b1052d82d6c1be60e0b04f98212c3f16173105e894c041ae1668b8bb6824641c320d5d1d7f9e42a9517176d0649887147dde0a13070982c8c1a460d1d049e8318c648a0d52a245c28445cbd788bbc8583862b117176d06498e0fc1c260a1304b18298c1a3a092306a985d6c11b60adb06f98202c1c16098b0ff990ec296170d0d05af5cc2e163655b10f8d58c2e2eda1fff134594bc468960b6d06b689e541be6086b17c55e42e2eda0e133b588284a9217086b05359442e1be6080b070d87ffc141a4d52b705c299417720a652e059982e2fca0815050a8920475ca0e6706b3830ec1276083b053d9a742b81724431d4e5b02e58da410134058211c17b60c67176f892049015680b93309402a90170ac333f983002a0173ab124808209c535a1790aff9c300458da4101076182b0ccfe773f30b9a8eac4166a0855150c8289ae7e7084706238291c17b61fdb061d8376c167617bb054382b1c178e17c706938229c18ce3299069d8331c1b8e1f2706c389222dde70a6506dc8c50aede70c650622986c2cde7098306ac891546aa95af384e699142d5e70a650bff978cc3dfe0957073b87e3c109e179f0fcf8377c17be17bf0fdf82dfc2efe5b9304ff9fdcc127209b91bad830bafee717ff27b98982c185d4f73863287db4a76609bd057e85df41b3a17c70fe38209c184e0a2705ed87f6c18760a3b049d82aec1a0e0987046382e9c16ce173b0743821ec1cce0907071d8af94733e5ce30600832c418ca0a65054985ffc3d9a7bb30f7782e8c2e2609e306718287c18f209d306c2828944c7e3a15137a838543df21fc134829c4c410ca0d1905a087cfc3f12084904d08827453aa0a4d05ba8ec62f7670c650bc28e854b5026d5318ae54ece18ca17ff3b59835cc733e0c6707338e2d417b60c3b047d820ec104e1f1933188c4745b5a24d107378287c3dde624d36d8826baed670c650bff9dccc2f0a0d850f778287cbe660ddb041d838ec17b60c3b049d823ec130e0ba7043d8399c144e2be5053282a4c17464871058982c6415c6170516e057cce3d9a5332b799c22645b5a1f18bb99c31942ffe1ecd1d4894ccc3dde73330f7298a02e6673a15269954cce49b26cb104339a93414762dad3fc8534ce3ffe4a4d2d40835b462a23d8926a9837cc131617ab18ae87cc4e94608d11a73578ce62c26c533119928ccb4665c330b6f87f7cc8a55a3385fe87dfcc8a54a3387228367c18be6712b119c243c2f1e094f3389570cea8660a0f06c78293cafc554338632829943eda0a932dc99894cf5a66453054e8208c18460a2304698334c3eae177705ff87bcc3dfa0b1305d387e9c10ce6a4d05ed830ec14760ddb0bdd82b1c137616fb0f8c95b4c3d9a7ed306f79a744197e52f12d40946043dca3d88bf69c3004483a09a904a682a84168156d3863285e141b0a2ddebd69c319414ca1f6d05498227414060e03052b831dc15fe1ef30f7e8230c154e09a705ed830ec1bb60afb0fd3822643e32082905349554ccea6178506c285bbc5ea2) (ReplayFast.packedGroup 6 0x75c707098388c3fa60d23049185fdcb78e0d1d1b868358c5f120da13a438203c17e62bff0bf987bdc1d161739061882794166267c78b9282d44ca8e0884ade3c20043e36089b04058382c14960a0b17c4895bc528a29510b985d71e116232fd05de85c6c3e36089b0bf98202c1c160c5b05258282c3ec60d7117c494c029d8f08b1063287ffc9ff66a872d438202c14960dab05b585bac10361edb14f9830343e1e1f353ac39b11c12da0aad05d6835c43f8a454706f98262c14b60c1305098388c1a4609bd197e85fdc9696089b0f7b8382c2e720a0b04f28be242e4a53010f9885cc4101e0b5104e887c14ca8f27ff06fc5151e1002176d04f982a2c16362f89197e98d2c14260e5b06ad82d6c931617f306058382c11960bcb0fc587cc42e620c31069082864714a0923072e8a1bad88f08010bb68324c3ffe0a6d0be9820cc18260a5b072d8356c16b60df30bf98302c1c1609f3058d8222c19360bcb0fc58be2465fa266f0f9882b0464aa0ec10bae828641a3a0a3d069e87fd2eb0f0c930fff8354c1b5a096d37438cbf414260a5b05ad837cc1c1609f30fc59ea1add0f0b1b044d837cc1c16098b05059ea1e5f122cfead43c7c6cf7f56a878bad8236c1be6080b052d87c6cb7f57c87864987ffc155a400716665d21e14ca1fe515f285eec17b62f890683827cc3fe60a0b0f7c837cc10160e0b0bfb8296c11b6089b197e9692c14257b07863287ffcb20e0d730fb990c1c1c1a4206a183c5ffc3ffe4e0707069ceec2e6e09b70fdb829dcbc361f76ac83c7ffc181a5106a483c5db4880e0c92a883d781cd40e4107a1039381ce7755e078bff9581c14ed4e078bff9afec1cad5607a1039a81cccf66bfb0fbb9ceead40f0c6506229881cb00e73bab103c29845a0942078f7385b5ce7755c07858d87c6c1be6080b060d8236cf5a1440786b18398c829558078400822c43ffe0c51070682984f7f140078fff8298c1d5a096d27fdc306c1c360df3040582c6cf7f7095b2dfdccbf414256bfbb33d8235a97f7624b05095cfee2fc651faa9fdc2a4c134e0e6705618e8741d856dfbaafd95aec1a1a1f0eaafdc319419ca30e124fd8292c4c1a43caa4fdc31942dca369ea8fdc31943ffe5efb05a4999eabdf70c01063287db43ffe0dc905e487b9c2dae0e4f05a490bec2dfa1efd3b5d82bda85f70a65310982ee416320af706ea9daeaa9f70a930bdd87eec14f60bdb0fed824ec2ff60c0706b3825644f9a2418afbdc5ffcccf60e57053b87e3c1bbe477b94249e5eaf6f70a65065c9cdead6f70a65045c998c2e6f738310f8c54dee18020cb1053282a4c1c4a092506788274c19220991381d8e982f2f7767b153a939ead2f717c704138289c17b60c3b049d82aec10f60e3b3c65539ee1baa7dcabb3dca9d49f35567bb6159f72accf70c01053287db43de643bb048a87c54112a1f170b9b822dc1a1e0b1f0f8f8237c19be1edf04ef820fc187e2a7505dc901ec96160b0d219d501eef77609cf0f7e87ffc3d9a65cb3ee5833349f3547bbb6159118af7776bbb31dd9f4aad77716fd05309cd2ae77752f121e59c5aac77709cd32e550eee3eda0a933e9d82ff414060e03056985b4c10ae0a570fdb831dc1b1e0d9f0b6f826fc11fe66bb0b7e87bf4105e76bb953a9f4aaad77772b38b559aee9176174d31658230c154e0da705ed824ec1bb617bb05dd912ec139a7dcb36159a744a5e2173ea25dc20343ffe209d060685cfa917762cb046182a9c134e0da705ed830ec12760ddb0bdd8291c17760c010fff9a74457ca173f060690cec161a68caa19dd5344fb957d3ba41d85bf4ca76179705db839fcdd95653b8fb682a4c8476082306118334c3eae17770b8e85d4c161a4e3b04e68344a9c770ba70bd387e9c17b61fdb061d8376c2f761f2704dd8269cb99640caa11dc2994161a743b058b834dced95743b98b097b2aa87708b106328324c3ffe092d19cc5a0eeece20b30a41dca124a075703b85188ad02a077529b29cd8c5843eda0a930fff93b6c1386082306118234c19a60b570fab835dc2eee0a4f062f87f7c18fe1f7f07178ff7cd8560ba70fd387fcc17b60c3b04058376c2f7609bb046d9a74465a20cbf05068bd4a9db77adb042882b9c1c6e09b734e25eb6ec9b6775b06cb85e5c176e0c8f054f87d7c1b7e0a7f0be78a9d4d856572b34715936e3ffe0e45048b82c5c1a6e0a0f0b8f82e7c14be16cf0f7e82834d856572b21585dd6ee2b61efd38588e924145e0be70f6782b3c3f9e17e705e7833dc2f8e0827051382f6c1876093b055d821ec1c762a75361594bc49255715bbf2d9056c54ea582aa0adca9d49cb57e5b8bab82ddc93620a2ea72ddde6cf4b60e610673910c417cd7a5ba62d82b3c3f9e17e705eb833dcd856572b29788373cb7165d2aa62dd916c1a2e09372a825916ec0b649b10f6b821dcd85652f12b959bbcc156d605b84f38315cd85652f12b959f0aa9f374db136155de6e1002176d068a82c542e2e0d1f056f85bb417da4c2aa9cdc22c414ca719b0428821c418e20ae7071b826dc1aee0dd70f7e836e454ea70312a785c66e14ca569b04e185d5c16ee0a5f053f828bc1b725504ab4ddc4ac14ca0ce706cb82d5c17ce0db9153a92f2aa5370a650bb68324c17d2489b0ff68394c3f2e17b7043b836fc3efe0bb9153a9df2a913708b13d8d825c41c8a0e17051b82a7c10be0c5f3ba88299417722a753e315ec6eda360dcd06cb826dc191e1f5f053f96b2c87962a7526d85b46e10025e1b05c085b9c13ce0ad70f6b8283c111e0c4f05278298414ca0bb9153a91432bc372a75350d8245c1c6e171f074f8297cb5964db121e55a86ea656316120b582984100208b1063287ffcbbd60d810628831c415ce097706bb82114796e1f310f7285ce413160b8b0bc585f5c1be6080b060582c6c1c360e6b1bde82db41c6a0a2d074a953c4a0567215130f9c2c2bbd755eb07308225c2eae5acaaaf5c5db41926516b24b5828741b861fc306298355c15da0c6504229ebac196a452b106b826f45906))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b7b04fb8c4744dd21ff704988ae22e61f4db12b3d54c3eea1e567ab187c31943ffe47570fb99903cac1e0b3eba87c27cc3fe60a0b06f98202c1c160c1b052d8236c113633df3b075043e87ee667b06ff8a1249f365e32bb07d2fec1c25560f853285db43ffe1fed23ab82334b81e1fcf06dc9883e14ca512d3e07d982ce0615c0fa6fb82992d81f098305088f7d2e81f6e0b362594e5ac81f0cb5063287ffc16921fff056682994dfee0bb90fff83834ebed5ff785869c55adfef0a650fe7836e4cbee1fff07069118c1742086135e252fdeccf6095eb9fbd99ec3eed53f792ec9e7dac7ef17ff303b50fde2ffe08c90fc7999ec1a9d4df785dc9d7de1baa0a613229597de13fa0b0d20ab5e7de100208b106ea9d5dc12c20d610bb0829c41ce21ee706ab9381c18ca0c930fff82914b80e33df10dc913dc1ada0c1b070d837cc10160ceb0bad8256c17ea7b7705598284a89ef176d0fff836b4f6ee175b0fad837cc2fe6176b060d8296c15d60b6d07098284ca0d254d7068e5edde19261fff2e688354c14360e1b071685fcc10161f6b04ad8a0b412e975778632921dc17d24277313b8311414fa4177051b8217ceea27dcaa0bbc324c94ee0c5304bb8815414b60b5b06f98382c13e61f8b21e588e5294ef5107075b9fd5c42456277a23b9b1da84ef0e0f05478393c840d6c778bff85bfc14ee179f0bdf9041a88ef575733ab999ec1cbe5456a43bc5ffcbb6e57b7303bc383c2f3e667b072f57ede180217ff052093a5c12ad57b78bff9ed5cf76d47b7b33d838faf76f17ff29db85bfc14ee17bf34ab54edeaeae667b33ab87ddca6ad5db78400822c418ca17e338db8314414a208710638825dc148a683ab8dbdfadc1c1e0a8f07279255afd6f17ff2b5b85bfc2f3e17bf322b55ade18ca0c930fff9cadc18a60a5333d2977e2e56f42b706cf826fcc8ad42b7b6e59d2dcc96e0b1f046f9915ae96f0c5f063f9915ac96f78b72c159255af16f08b1063282994192617ff0fff825c41c8a094506a282d141a2e0937054f836c41b260acf223182184148a6c2b04f982fcc14160df30bf98382c12161f4b0695822ac1356086b0bb58306c2f360a5b075582bac1136233106b682db467be0a2d05098384c10c60e233a1b82664d1ae6fd70f9c87f9457ca0e910fac944ac2e862de4ba1bc3194a7d20b2f1240834e418ce0e670bd782f6c187608fb041d8209c43be6b7ab7ebc32c414ca176d04cc82f84a9ae0d1d045185ca41bba506905aa9652c14f21f79048887f542fde0b51074a92b5c43be17c70fe38209c184e0bdb0fed830ec14760abb046387c1c10f6090704c8826341b1a087904088313463094ad78fb69335c1b3a17c71daa82f6c4c8208fb1bd65335e1d520c8312ea5535e2eda0995052e87f5415ea0e74b46bd995c43be59013dbd823ec72d24a2abfabc306c1be609f3058d90f2c5f715757b33d825faceaf667b06ff51d5eccf60cfebdabc243c1d1e6b578bc78213c129e6696a9abc31943ffe0b4932ab5f55e1d1e1fbf36abd99ec1afd4d578532999ec1b72092eb2abc7ffc50920c0d06ea9a55eb0ae7dcaa4abc8884c8ad71578b6695d2c49025ff2a0abc5b34d8157e578532832a4104a412b18ea83a0c416966578be38209c144e0bdb061d824ec1576087b0733838ec57ca24810bc887e449a9653e8aa2bc2fa4f60d64578fff83834a0ae5857863287ffc169252f136155415e3ffe0e0d27cb8c384c6163f3919ef53e5e2eda084b0525837cc1016086b0ff987c6c697233df30cc54e5eb816354d1ea085f1c144e0bdb049d82aec76bd5597840085db43ffe0d15058a85d7c15be0a3f06af829f4119a21b90fea57a5ebef609feb74bd99ec15fd4e97b33d8335aed2f0dc506a955a5eccf60bfeb34bc2d3cd59673fabd4bd2a5c852e080d36fd52a5e18ca1fff06b987dcc982d4297863282994842e17e5040a9ab2c49020c4506338299c17b61fdb068387c1cf42e176d298b8218c110a080f07318358cd02e741735f38347412467a0107098bae45f115317845887ffc9ff66a872d438202c14960b6b0b758206c3db629f306069d61c3e6a6c4704b682ab4175a0d7122a3837cc14b60c1307118348c3df217f6bd0bc31942e720b390f7b837dc73fe09431f7f5085e18ca6c1706229305ad82f7de7260bdcfec169d7417858d8226c1be60e0b05058be24443d6817997e82ef41636171b044d837cc2fe60e0b04c58316c14162f892f2585cc43ec60bd13ae35af9edcce61e70bb69319c5f1232fd24f35f79e2eda76bb27638218c80ce4c67197e93d9cd5ce61e717c49279ec69631bf3d0083472c3cf1fff04f987fcc1be6080b04d585fac18360a4b046d8a7cc181a306eb573c31943ffe17392cb387bdc1be6098b0bf58306c14b60e1307119439c3e622f893a438affc3e1e0c0d17a95439e11621fff04f89252c165a0c0d06b653d9e19261fff3e439b99cb2ce0df304c58306c12da0eb324a58354c3eb608db0bf98202c18b61ff317c498d2c637e53010fb15659e192609f30bad8be241aa6634b073185fdc9a4e080eb733d199c1be609f319ff8be24f4014667864987ffc1d960c1b052d825b41d660d53046d8202c3fe62f893b795319e19261fff058d87c6ce6160df30405830342fd60c1b046d9ba1c5019406784588319419261fff074998a9c2fa60a330696838b4ba021f0f04058292c1b560d7130d38384c137a32fd25a582c6c11361ef706f98382c2e72098b0505827945f1271b0b0d3c22c418ca0a5b05ad837cc1c1609f30fc58be242e6225c524c587c242fee080f269382792c54f176d3f13837cc13e6084b058d8216c2eb62f89197e98d2cb11617f73b938384c1ab6498b06058203c3ec60bcb26938e43aee4f08b10bb687ffc1c460923248383474101e093d26939812c479a51270b9889e4412d94d278632829942e720b390f7b837dc104a0ea52b65953ec57c95127b0258c394cf8e1f30bf13c31942eda0c930fff8262c13560c1b052d825b416da0aad05d6830343e1e) (ReplayFast.packedGroup 6 0x1f7f063287ffc9e7e0b49153a98c3aaf7f0c65064987ffc9dbe1f7328df8314c1aae097705a48291440aa0a5b04ad82d6c1be6080b0705827cc10960e1b0fc59b0ac141a7bdea8dfc22c4192642bf05e685f34132e0eb706ea831943ffe4edf0fb982d2412da0c1b06f9827cc54ea567aa15fc31943ffe4edf05a48291418ca0a650bff87ffc9dbe1f73349f9e5ec1cc20ce7048b8365c10ae0e5705dc98e7a9e7f0c650fb685ffc3ffe099d0f8b85cdc163e08df0f6f8277c17be083f061f82d2414ca0bb9063287ffc9dbe17e30fb982334cabd693f8400822c42ffe08510628829443f620ae70b6b838dc2e6e09b70fdb829dc1aee703f06eb831943ffe4edf0fb99cf7c14fa2a7505988262c17161f8b06f98202c1c16175b070d82d6cec1d703f853287ffc9dbe0db90466831943ffe4edf0fb99f6bcc41e25d9065b5ef7e18ca1fff276f87dcc602973df911093b7aa7bf0c65054987ffc1b9a1ed306cb826dc1d1e0a9f06df82efc14fe0e7f05a48299417720c650fff93b7c2fc61f7304669157a9dbf0c650bff87ffc169263f72fdb90fdcaabe7d570bff9437c99be16ff042785efc16fe5e96a66fd9c7c89be090f0bc799a5a89bf6d5f39fb99d5c14ca0bb914249cc7aa1bf17ff2faf93d7ca73e0e76afafc5ffc121e6b56a7afc5ffcdabe4b5f0b7f829dc1bbe17bf05bf91dea96bf667b338f9cfdcaeae4bf726ab838fceabd6d5f8bff9ba5c2efd755fa98f824baaabf1ee727035957e3e3e455f84009457c170209e70f6b8323c863d515f840085db4803e0915068a82c54112e1f37252f87ffc141a490b0fea826f4e0dd4a5f8632831143d9e2a7527975097e2ffe505f070b824dc181e0e0f058f8367c2f3e0c5f382f9883ce63e0aceb82fd4fdc113d505f8fb685ffcaf3e0c9d042b8363c2efe401f374b55e7e180217ff31cf8250419ce1ed7073b9007ca73f667b047b58e7e100217ff304f82a043dce1f17072b82d5c1c024e070bf19c67c101a0d0d26575c67ec33e53f7054b5867e18ca0cb5310792abce81e0be704de831143eda0a61324f87f9c14220983390f8af9475be17bb172f82f6c167a0a43055d8ad7c1b21649f863285ce454ea57d1197f8c6dc5aee35613b075827e2ffe5f1f0fc79e5eabe3f1f6d218f99c7cf63e099d23db59c7e3eda0e9d2b4b5ec7ecd2e667b298f824bce63f2a753afb54c7e9f5e620f392550c7e10020c650bb685f8c803e08c9066482b241a1e0a4f052287ffcc23e0a0d3ed794ebac23f0c650fff82c34e81e170f06069dc14fb5e5fef067b826f47a82081934bd9e0b2e43f0983210f8350c8915421f85088a5d43eda0983220f8330c18aa0b3d16b25107e14221f91055d83aec17b61fdb04a387d1cd81d401f8fff82834a65d5fef860087db4dd5e50ef046483724179217c90fe48379c2dae09d7048782c3c151e0e8f04209c3bcabde0d0d32f7557bef52e0af6b2f7c319415261719047d82bec17b60c3b045d85eec2e0e0c6704dd8269c49020ec3056194fec13060a830f7b8274c19660a430539837dc1a722be50bc88db041522098505848203c41621f2504f28d734daa609aab877de7dc3e1d50ef860087db4acde09150f8a82254152a0c970b9b822dc1a1e1f1f046f8337c1882636f3cfb82d7ac6df0a9306869d9bc1a6a0847052382f6c187617bb05638319c134e2481076182b0ca7f60a8304e98290c18e62be51b6082d32ecdf750f23dd559be18020cb13e3787d8411c217710fb8992bc1a1a5e81182f8ca72f8df546f042887b5c3e6e0db72997551bee0de0e37050785c7c1d3e69af345785b3ae0df77af06e6826dc191e1f5f27d79a6bc2f9d4faf85f493cbaef5f55af2ed79aebcb75e0be93f5756ebecb5e1eceb5d7df6bc875e0ad729d7c33dc14c25e32a1d7d2abc8b5d7daf85f4926babb5f088f0baf92abcf3ee093eaad7d2abcbfed65afa5579565a8b5f41af3cfb8373cd35f750f31e5526be10027d2f04c09cabc835f79f7065b5fabe166e175f27975babe10020e8107308339c3dce09170f8b8365c995e4aafbe0782992e55f17ff0428838dc136e1fb7053b835dcc41d4caf840082a04f3ee0a96b257c279c112e0c57379783a5ad15f0c650fff93cbc141e171f05cf8297c965e4bf6b797c8884f3ed4f2f863287ffcfa5e0c8f0faf836fc14fe6d572597c7dcc4442532f8632829141baa530ebe97c20042eda42cf068a82c542e2a091d056f85f7c160216ed05f69c4be18ca1fff14249883c1abe4c2b248585f8c3ee60a450fea8f624137a0c1b050d8346c1be617f307058212c3e560ceb0bad8342c11960cab0fb58266c17560c6525e78920418ce0e673e6782f6c18761faf047d820ec104e444b121887dbc3e5e0ec532648f3fa979f08b106328324c2ffe1fff248282664a256172915f2904acb51e1faf0fb792b3cad9e09e5276789644175a170305e9835c43ea20af8a767c7bd411b209f4ab67c31942ffe0dc504e285c0c17c20e74a567c319440b21f250fdc938f2859f284922675f33e18ce0e6705ed830ec11f6083b04139adea899f0c650bb68324c3ffe0dd531079dd3c1c3a085333ab822fc2fc61f7338db5dd3ec61e0801063285db43ffe410f0bf187dcce61e0cc90564827243dda170f12c28f624b8660a45060d8286c12360d1b06f985fcc18160e0b0425838ac1556175b06558266c2db6172b05d5832c414ca0a932c4789204920a0999346b9263c137a21df0ba18384c2f8e1fc704138289c1c460bdb0fed830ec12760abb0bfd8261c16ce0b7b043d837ec1c762be536c798e3c13ee537b070a85e94174a576d04e958e3e3eb2628f074c9d43417ed6d8f863285ffc12ca17650f9c87d641d32750d334782fda931f0c6528958af94825609f72d4782fdc9c7a548f314785d94cd1f1f790fa8824c4cc995a8f86548226446aa08fb05ed9f95ac51f0c650649938f4a91e797104f285e0ced2d548f86328324ca8760ca5116c5623e18ca0c67073382f6c187608fb041d8209c43be6f3335bd822643e32)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f73218f5f7fe18ca16e518708a164103175ff8632829943ffe4edf0fb9836e49702431ea4ffc200418ca0a650bb685ffc3ffe4f3f36bf83454162a17150b8b8225c166e1f3705878347c2e3e175f0faf82b7c2dbe0ddf0bef87f7c160216ed05f69c3fc3d9e0db9153a82d24e25d70ff863287ffc9dbe0c45053e8283418ca1fff276f87dcc3faa086b0535839ac1be6080b06058212c2eb60e1b06ad8c384ec1d6d7f845885ffca4fe097107228385c1a2e0a37054f8267c2f3e085f06ea959fc17d20c650fff9dd441692712aab3fc319414ca1fff276f87dcc159e0db905a49097aa4ff17ff363f85bfc2f7e0b7f215f5b1fe2eda0c9329ef95efc3fda0bfd072987e5c18ae17b7043b82e3c173e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xac90b738279c15ae1ed706078283c111e0c8f04c78363c3f1e0c4f052795ffc19ca0c45067b836e454ea44ceabffc29949dbe75ff067b829f4fbfe0bb9063287ffc9dbe) (ReplayFast.packedGroup 0 0x7ffc9dbe08cd04008319414ca176d0bff93b7c9e7e49ff05c0823241992))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107)) (b8 : f 8 = false) (b12 : f 12 = true) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 73, 79, 84, 136, 145, 184, 206, 213, 215] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 73 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h73, h79, h84, h136, h145, h184, h206, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b39 b42 b68 b72 b92 b103 b106 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd86058687ff41ff82ffa07fd86ff02ff407fa1dfc0dfdc0bf833fa09fd00fe0f7e83bf606fc1afd057e80bf073f7833f00c343a1a0d0c050d0c86c1218021a1e0d07060306e1a0c0a0d0106870303034081b0406000687fd41fe82febe07f41bf505fa80fd077d41beb02fa0cfa827d403e83deb83bd01bd435ea0af402f50e7ac19e809ea18f5047a007af0fba07ba81dd436e816ea0375875d013f41aea05741975c12e802ea18fd0f3a073a819d61a740a75013a871d031d7e04741875043a823f001d43f6b07da03da803f43ef81efb86ed02ed40efa03b41db506dac0b68336a09b500da0f5af0dbe05be83ad40d68356a0ab580ad00df4196a1d7c04b5c31681afa08b5005a0f9a83cd607341b3502be82cd00cd7c32f83a6a0d35049a009a878d60e3406350d1a828d008d70e1a061a810d43068106a003587f503f540faa03d41dd5e0dd405d50cea8275007543dab076a036a86b5415a805ab87350335409aa18d408d5803507d541eaa07541b55fc16a806aa1d5506aa02aa86556095401550f2a83950195704be00be879f41cf80cfa1a7d829f009f438fa0c7c047de187c087d003e87ef03ef40f7b0dde05de80ef434a814ab80950715418aa04541855042ac00a83f2a0f9503ca0dcaf82e500e543b2a0d9405950ccac1328032a1e95074a034ae1a940a95014a876f072541b7b02de024a862541128012bc3e281e2a07150cde04de86c560b1403150e8a8345014570c8a048a804543c281c2a0615868502854042a1c140c15f810506054102a00141fe507f2c2fc80fca1be500de0f5ee0be40ebd035e80f9077941bcb02f20cf28279403c83dcbc1dc8357a0abd03720d7280af61cbc0ae50172832f012f70c5e0e728339409c811ca00e587d9022f41eca07641b65f05b2005e80d943e783aca0d6581590659412ca01641e65c1e781cca066501320e328319604641865039e82190019787e906cf4167a0fa407a5019ec3a78374a0ba5069e029ee03a41da50cd2864f0269601a41ea50752824f01a97f86a9004f4154a02a41e3d0e52c1c78194a04a5031e0d1ee18a40a3d0452802907c94047b0e1e079281c943648187bc0878164a183d0e920692820f6052419250092878903897001e0312868941448044a1fdd83f701f74384a0c240425f0c120dee820943f880f8a1bc582f102f7407ba1ddc0dddc0bb8078a1dc506e202e28671609c419dd00e287b102777807703b140d8a1ac41edd0562c0588398a0cc502620c62e08c400c50fa283b703d140dbb03a20da286b741688068bf0ea206a2815141288028a1e45839101914348a0a440245c188815ba02dd0c220422873760cdc1f85026e83e101e1786e102e143b0a0d8405850cc2c1308030a18dd0f420742e08dc00dd0fae81a100a14390b07ae03ae832140908310be08841f05078281c106c14160b01820e82834140a0836bb864102d7406ba090401050eaec3c081c0a0d5d030202aef0cae0e028301412b802ba04058601020143cba0e5c065dc3ff01ff217f903fc0dfcc17f007f21a5d0efc06fcfe05f80a5d012e867e0717418bb04fc022e807e43df01df381be06be430ba18f808f9007cc3ef01ef2085d01bc002ef0fce07ce81e7437383af20d79815e02e7432f209780179c3cf01cf206790d3c053c809e61c780c79023c861e021e7c00f03f720fb903dc0ddc82ee603b8039d0ece876e036e70cdc04dc806e43d701d7206b986ae02ae41b3a02b81cb9e059c199d065c812e022e43e73079c039c86ce416700673874e034e40a72099c1939806707a741d3a069c0939f804e078e41c7206380a39011cc187030720839001c0fece0fd807d90dec82f600f64353b054e02ec8676413b0053bc03b0393a1ed9076c064e81b66049c1ad9056c80b607367026c0c6c8236401b0313a089d802707c741eb207581b59f05ac01ac875641ab00ab219598256005643cb20e580659c34b014b20f1d012c038e871660c5804590c2c86c702167801607e641f321b980b9901ccc3b301b320599058e0ccce031c099900cc87a6074760e980d1d028e86a602a67fc053039320c99024c0c8e86266089800990f8c83c601c670d8c058c824743a301a32011d8787014641c3a19180919e01181e19070c8186068641433030e010c870641830343b810602874303208180019010ec3fd0383a0fe90bf403f4f86fa02fa407d21de80de902f4c33d013d201e90f74060ee0ee81ae9057480ba01074303b040e0e748007419d009d3c31d001d21f6903b405b4875a61fec05690cb4825a005a707f60bf6879a41cd00cd21a69829a009a418d204681869f821a001a43f520fa807a90dd4c17500fda1bed05f601f6e1dec03a90ed4837b036a40b5304d400d487aa41d500d53c355005521ca906540c54822a600a81f29079481ca06ca702f6059480ca433d813da01ed874a07bb41a5205281929f04940094878a41c500c521a29828a008a41dda1c280c29c08503052082900140fe483f2607c806ed0de486bb02f2780f20772415da02ec1ced0676c09d831da05c90ce40f64e08ec00ed036486b202b2602c81f6d07b6873201db7f0db605b680db431903ada1f49835b015b41e921b480b49c06903a92196d04b600b6879b60e6c05490336865202527869b005243c920e4806490d24c0490189204490c240536e026c00490e36831b03e240f130dc4023680e243b101b13e0588198904c4806207a241d1303440144872241910091386220222430da0f0807090d84c10d81612030900360fd6f07d603d681424321012120109878203824375a06081a09c141004121c0906040204c3010175a03ad04040004fc3fe03b5a0dad07f80bf881fc61bf00bf101f8877c037c702f80cf8827c403e03de20ef181bc06bc40b5a0af002f1e19ac1cf10678826b013c431e300d60478803c43ee01ee381dc06dc43d5a0b7003710eb8c1d581ae2057103560cb8f825c005c43ce20e7006710d38c14e004e21aad0e380638e04700aad0156861c021c400e30fd807d881ec437601763c07603b620db102d80cd8826c601b01eb10358872b06ac705580158872c41960096304580f9881cc41958095bfc06603a620d3102980c98862b61e3008ad0056838c018c70d180518808c43e581e5a072d810c060c4106200301fd1e1b2c0b2d0196874b034b41fa303e80de882f4407a01ba3814b0274403a21ed00ed10368c35a015a202d10e680668f8134064b431a200d01f5107a8c0ea036a20b5101a80ea8e092c0d5102a88654004b412a300a807288194434a03c5bc04a038a20c5102280c28821460e2c00510316868b07e4703c805c880e443b201b2205918664028b4132201900e91f808b06a44152202901c910648c0920385a0c2d02160c16e0890082d001687f303f3401230f88078881c4436201623c0f98379a0d11028805e686446091001110f08838400f3703080ee683734342004221c11830401044302208100011f0ff007f081f8437c017c203e18778037840bc219e009e1c03c03dc20ee10d70057080b8605cc1ce10ce6833802737863802384039a00e01f6107b0c0ec036c20b6101b00eb0e1ecc0d6102b08398019861a600a61013083b307187f03660d668318408c030c2006186e802e8407421da00da1c0b40159a02cd0e6606668133618cc19a1046682680068787a801a8435420aa002a10650c3140114200a10f900066e1f4c0f4d03a686d307484169b069001a6875341a980a9be194c094d00a68793039340c9b0d2603108688414400443829300934389a0c4c044d0c26c1098009a1f8d04100010f0fe007c683f040f18371a07c186f002f0407821dc00dc1c0b8033820b8d00e00f60c07181d821ac105600e60fc1980098218c10460006087d061d8c0d8d02c683d001d0705a00ea0835040a80328209418050079041c820640198de0a400c410420801007e041f0303c00dc082634170007038360006343d1a0e8c068d0cc0c130003021a8d0f400740f81a006a04151a028c0a810140c3900190204810e460646e048c08810040862307c041e0303800d8082c040600111bc01183a021f0d07860386834060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec69d74c7ffc139a2f691550822b279d3167d04414b3a6144208b09a74c7b1c2b8e171b054d8591c3c4e0c2712a44bda63ffe09cd065a49da618e21fcd0bf14ada619621fc50fff85e243f120c709ab4c5ccc4ad31fb304e58f1a252d30bcd0bf14c5a610620af090b4c5f8c7cd3173305f54b9a617961eb30ef5499a62b120c2c9d34c5ab416ba1d949934c5f1412c922698f1c8209278d31655052a85f7410c12469860082ac416a215511c64481a62d5a222904714bea618020ab10f138549c3a4e171b054d8266c3eb60c9b0eed8fca273530c01055887f1c2c4e171b04cd82c6c3db616db1f944aaa618020ab10b238251c3a8e171b054d8266c3eb615db0f4d8fca63e6208b105a0820c46a913b298b8d8789a56530a310f4a87cc4714217549694c266c146230a09294c20943b120a0d0ad2825d42aa53e29841282f14105a1d889314c5ab42ec60b630b618d6224453176305b187c8c11460a93046185fb250531fe50bf64c0a62d5a08e30bb182d8c198616c31de4cd42415252bc984718330c2ca60af49ee4ce52411c52dc98b8d87b6c669125c98b5685d8c16c616c31b84487263eea0cf5062985b326d9327e105a049b26134a3ac98fa2831c255930c01055887cc4116208310ea885d4471930af105a08576c15360c9a9fa4c28242d992f498f13896242e36083115a4c7d6c3e61334985588209410920a4905784d52612a20af092a4cd22411c539498f638571c2e360a9b0f138309c6c93176305b18330c5b112a4984718591c128e171b054d87b1c3f8e1527044185d8c16c60cc31c444be2611c61ec70ae385c6c153616470f138309c4e112d898f9182a4a6b1308a30bf64962615621e270e9385c6c13361f5b0eed8c4226d131d51057849a2615621ec70ae385c6c15361edb066d8c42269130b6318448e2263da60a929444c22343ffd30898b5685d8c16c608c31b84c75742fd927098bb18cc245613085305494cc262d5a176305b1832746a1317230bf649426148a090d05e98259262130af10ea8822c27c1315cd0bf14b826188a0a929b04c2fd43bea162304e84a8262e6615aa9904c22cc1855220992408f0263c4e26e11ea8890262e361f5a9c04c300415622ef10b238251c3a8e171b054d8266c12b61f5b0f638576c3d360c91054887a0c2d06167d04fe8ee845ec12ef1860087ffc6aa224b1137089a446f821e830b41859f413fa3b511d908567c3a5e15b51f388256c2ab61d5b0b8d8226c15360b1b0bdd859ec19b60b4114d88e9c42ea21d309f38c3244152208110bb08ba8274e30ab1041285ab411c6095b0aad82d6c2e36089b0b4d87b6c11f60cc705fd82bc43fa21689059c825943ca609450f7e82ca416a20c9d0b3c4a6c62de20951045882c34656217330fd98272c5ea208609958c32c42ee6092b0638828442d6924b18fff881443d0616830b3e827f477420a9b0fcd8336c1676087b05bd8f54476423b510acf856d4146208250b5687cc43a620b0d1e688324412b60b5b0b8d85a6c3db61fdb057d82b1c17f635d11de882f1418060b5d0bae82e8277a308250471825943b121e530ae982a4a6ba30ab1041285ab411c60af10ff88554412ca1d390ee98300c2f8a1d5d0bae85fe279a30c01040887a842d6a0c1904958553c2e6609cb17a8c29542fba1d8d046f4ed462d5a08e30fbe833f47b813d5186008c94415613551860082ac4632220510f4185a0c2cfa09fd1dd082a6c19b62b911928c789c3a4e171b04cd8256c3bb60c91054885a8466c12051860082f1c54c2099b0b5085d6c19212b9184fe8ec8477421d2f054d8336c14621f3105868ef82632326e1134887a0c2d06167d104849a4618020ab10f638571c178e171b054d8266c16361edb066d85d6c41c120918558820942d5a08e30fff827f476421d2f1e0882a6c3cb61d5b0efd8324415220811068885d843d1209650f2982a4c2ffa17ed0fbe8868278230cdb18084b04615621e5b0ead8324415120d109808c300419360b411df082c344fc3175104584ef8619621fc50fb187ffc3b6a20a104e58772c2e660ab30bb9824ac17d60bab16b085ad24dc30c0105588789c2a4e1d270b8d82a6c1336095b0fad8326c3bb620e1864882a445ec30b410be087b843a622b61854482bc266c316110e9885fc415e12d618508832d418e20bcd0fc485f8c1866174d06564b9863ffe1db50b5a499863d063b210b414a98615621ec70ae382f1c2e360a9b04cd87b6c19b6175b0e9883244152217f113d0c584415e13ba1855887ffc3ab615db064882a44102216110bb082bc417c221a18acf856d45d4308350b5a8ca8410553aa18fe882bc2554315ab1950c5ccc125522a1860085f04104208b10faa8e28615b6169b04834c2862db61f309050c7ffc3b6a16549790c7f143a8a16a90b2c4ec862d5a08e30ffe8200c2fda177d05494d4863f8a1e850b648226252430c910548878447c4309e105a04b8862d5a1e830b41823f43ffa17ec9910c2ac43ab615db1610c3244152209111c10c778415e128218fe285764458120218b56874f4187a17ec9be0c5ab411c61e830b41823f415fa3dc18bf685ff4152535c18558820943ab615db0efd8571c19220a910f41877843d320af10f448259245831fc50ea285aa418b134c18400832c416be093f10604c30613361d469060c260418e20cb31ba0c2acc11e527418bc6820fc49012b41860085ab42cd21e69192082864167a17ed0b238251c3a8e171b054d8266c2d760abb0f4d8c10264830c010a9d874ec2e36089b058d822ec3d76304185a08546413c2099897c0c2ac4104a08e30a9d874ec1676171b044d82a6c3db615bb0f1387aec3ab61dfb10408920412ca15c50ee282bc415261de1057e85c4412b20b989240c209411c61e330a9982a4a41030ab104128238c148a16450ad282bc415260911040185b625a030c010b56831a414d20b410bf682784145208fd0b88879643b313a01860085ab414320c190514858a418d20a690bf68a00616821d471000c266c3d35) (ReplayFast.packedGroup 6 0x1d4504d24dad610021ec9044c8562c3b161eb30ad9857cc3c5615f104e0828d2516b0cb10fe287d8c3ffe35d50fa2830943a8a08c51cc2831c42a4617e30f96875f4586a0a35061a85cd4116a0801055687e543dca09e504b6826042f520a5c961ac2004155a0a2b0b15878ac15661eb30ad98282c2be6091b0ec5857c4172608990a8e832e472a935d58400832c43f8a0aad0fb187ffc6f2a0c7105a6876143e5a0bcd0bf1875f444aa08b304658269452aa0a2b0b15878ac15661eb30ad98282c2be6091b0ec5857c4172608990a8e87ce472ab1ec10fe44a55610020aad051a830d43dca09e5045a825b4130217a90b2c489563ce61ef30f45830ac2c3615f1044c828d417261dc1065c879426f2b0aad0fb187ffc2f9a32950f96875342fc61dfd0669859643d6a319585bc831743a453e958a9d87a6c6a7136958fe287ffc2f9a1f4510124ca563ffe17cd0b844f25611160b8b19624d256104a1e6517a489202512b1631198a4c256762a0824904ac7f142d521d450bbc4dc56140e2dc910024ec5615fa164505cc4cc56104a1ea304e282fe412ca1f850e9c4e4563ffe08ad0be68a052422b08e30b238251c5492171b054d87f1c2a4e0b630bb187c8c561134158eee8fe12482b16871c0ac226c11b528158fff832b44fb208ac9ff2c7d8c5f4a1ffe9bf2c3004156216ad047187ffc145a0c750b4187a0c6f8227650ff187b4c2ba61efd0ff2832742d3a34e505a08e9942d9a080905048788269cb0c01055887a54121a1e310b5082bc419221df11fe249d9618020ab1041285ab411c60a9306018214c60ca16530b4a8757474ca0b41129282bc42c9222a49d32c300415620815057a85f0411a21f1105488222415e12865854d877ea60cb16ad0ab689e927f4b0b290f3c4be96434a2d5919d249e9611c61fe30bbe8f912674b0aad0fff8869455721f2d0ad585ccc12561fab195248696155a17eb0ff5822cc1566152b06358ca965bf21eb49152c3004104a08e3179282a4c2ffa0cdd0441856844a121efc9792c209411c61fff051687f8c3c8a0c2d04b2824342a6217c49292c2ac4104a16ad0471878c4121a0c8904c485624105a0ba104b282a4c2eba1e5304414d0962d5a0b6317e285d8a504b0d1106484c0964b9216829012cfb142e113fc5863a87c425f8b16c3065185fb24f8b0c010fe38589c2e36099b058d87b6c2db6334911fc4e71618020ab105c885e442e613ec585f987fcc11661eb306458212c658b1619062c48b163d8e15c70b8d82a6c498b1e2706138c0a2518b1edb0eed85c6c13361fc70e93881a24e8b16ad0faa85d543d2a169511f485fb4153a1e8292a2c749c605139458b5687d542eaa1fe51f3c4f916180608829722c55343e5936458f6d8fb64748b171b05188ad22648b1751102c85cc2788b169b05134b1162b5e344584e187d442ec60a790413881161136167a9fc2c7b7412d92f85865887f143ec61d8505c28bd62670b16310f5187cc42fa61f5b0b8d82a9a730b1fc50fa28231471b121858ec2826927d0b0cb10fe287d8c1a0a0b0504d24aa1619621fc50fb18bc143ffd2c8584e4825b2690b2409058d492162c4e2d291cd44a2162d5a1f550baa85f947cf12f059082858b42f9a0bcd063885f8c3b0a15f10ebe822646a421ec90f284a4162f9a0c709882c33342aa52105865887f143ec61fff0f9687534169a17e30638823143bfa16590b848bc843d520bd09802c5ed45d71200586008281c120e171b0b4d82c6c3db60adb11fcc9a646d913df98b2c8b7e62bfa096c9afcc7f14155a1f630fff87cb43a9a17e30efe823142cb22f210669821743a4522f999ec8d96459f3277906004d3e63ec608e30fff87b34179a17e30b4982a4c6ef31f230be949de66ab236c89dbcc332c13492b7999a48cde64d322ac891bcc5ab45cf2287896bcc789c2b8e37c092bcc5a1c108e279894bcc7a742fd931799df4885e676720a189f3cc5a542fd92e798f038341c1536099b0ae387cec443122798f3e8590c17252c7996dc8571a68f316a30bfe85f4a70f3178505c94a1e6191a1f5506008323447712fb9863882bcc179a15b3060d85f8a67731f5511dcc86647b73081505a04b6e615360b3a9adcc7a0c76a216829cdcc26742fd929b98fe08dae2637308250b2482f8415212eb985f287d526d731ea105a049ae62fda152905a04aae63f8a1f630fff820cc186617e29a5cc2ac42a76173b0b8d85a6c3db60adb19a482bc410621f309d9cc30042d5a162905148f4e62fda096905a04d4e618023be9050c859a43c520b40909cc2ab42ffe1dcb0eb5855542caa0a1d0fee4c8e6195a08ad1e1cc32c43ec61fff0be682f3450730c710ba685f8a4073153d041e85fb25fb3200105a04df661a1209d093ecc2f3471b13bd98f4d8c30467b30b1b064d85c6c15361fc70a938c0a273b30947114c82a6c2bb633489f6cc30043db615db0b8d82a6c3eb60c9b1b6448b662ea20b409e6cc5c6c3db52cd98fff877342b9a38d9865887d8c3ffe0b4d0ea68bd6618e217e30579856cc18352b5995b48cd666ad2177291acc58447c513d598b7882bc25ab31d4d0bf14d5666cb21f31134c85f443db625890b8d87f1c605136598fad85b6c2e36099b0f138589c60513c59860085ab477d21da104b48a0a416a930598ae8833e240b317b5040a82d543fea2799847187ffc145a21c899ccc20942d5a16391df4828642d0615291c0c4a666132631998ba985f8a433316ad0baa87d54132a2828934cc2ac43e6208b10be88da2245330c0105588591c128e1d470b8d82a6c13361f5b0aed87a6c3e6208b10ea885d4466330af10be882d027a331e5304a24b4662d5a153b0f638886272330c010b238751c2e36099b0fad854ec3d3608b1050c83084168122198f4185a0c77d20a19120cc5a747033175d0bf64a06618021f5b0a9d87cc42b423be89bf4c20943c7238089df4c20942c720c1899f4c7924104923e9860087b1c2b8e171b054d82c6c3db60cdb0f0387d5416823349167449ba62e36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fc38fd585ccc2ad527c38f4285c6277870cc504d24af0e104a1fff05168270c2ec60827044d859ec2d0e08470f3c8af245d870af5042285b324d87082d05784eb0e4ffa090a9561c77242fd132c38be687ad245871d4d1dde831c259870aad1dfe85fa249871e190b8c4e30e3a9a0b929461cd50c3f8930c38b628571476853f438b238789c764137438fe2828143b6d3b43857882ce419a20a7891a1c2004155a1d4912a14d50e3c0a1f7692a1c2004155a15490f74823da428724811adc4f90e769a15269721cfef41269364385588209411c61e45052982bc415ea08310b438e0541661384384a28259250870825047187b6c3c4e334915bc82a4c19b61dc5054d877ec12c93d8384cd8749a5b070b4506384d60e3d2a2fd892c1c246419b13983977e8c0125307089b0b934c60e2fda1ffd04414fa0e2fc6155305e68b9124d070c011cec8f1644a0532838e938266c3bb53c83857e82a4a590736031d004d20e11621f310ea88c5a25107082504718591c3c8e09470b8d8226c153616bb0edd8549c612a0a9304018ca724a070b411c81c2c6c1936171b054d87d6c2bb62b789b01c20942a76173b1a5c85c6c2d360a49058d87b6c15b6377c9c01c5eec2af61d390afc4800e2bf23ffd9bfe87d6a5ffb39d90bf64dff62e36157a93fec5ccc2ee53bfd9b3e8777412d933fd8fe2875f4170a1f1896fec3004144216210f3c4e7f611c6176305b182b0c5b113efd9ce28f3f25dfb0a07048385c6c2d360b1b0f6d82b6c79fb33491bbe4b3f616360c9b0b8d82a6c3eb615db19a487cc27efb3c7d04714bdf610060a929bbec300415621f310458820c414620af104a882d026afb1fc716e48921272fb1fab04b64a5f618020ab105c8821442ce225789b3ecc9f41559267d866682bc274fb090b0ba2885a264fb17e905ce87ba278fb1ed30ae98303268fb1feb155c491f614322549143ecf1142e75307d8f5182a4a40fb171b0b234fef63d062fbd8f838226c138d27bd9d9487f1a777b0cc50bf14aef6156208250f8485a2412c92dbd8b4e831e26b7b16ad047185b0c19863dc098dec2ac4104a0bf10b04825926d7b08e30bb182d8c4b920cc30f698251c152634bd854d8549a497b0c010b568d0f4427a1fc7051385c6c2d361587056385cec77d2175d0634856843b420c0304718574c3da6090c909ec5d8c4b9209c30b618591c2e360c3b0a9d832a414313c3d8412879246659343d97ee890f63f8e0a270b8d85a6c16361647146e4bf762d5a08e305b1897243da61d5d0b238791c2e36089b0a9d85b1c74020c0298eec32c43f8a1f63065982acc11e61feb063885f8c130a174515ae4b376156208e30526879342ee928dd8b9d8c5e261bb08b30ed948376196217730ef98ca5418e1275d8f7e85a7414312b5d8fe282ccc19661733055987d2c4abb1feb100e4e5762d3a0ca894aec231c3d8e1fc7044185d8c2d861efc932ec300415b21ea1066c4c9763f8a1e850b648a6743dd1345d860089e74684a1fc70b1385c6c13360b1b0b6d8d6724f3b0c010b238751c2e36099b0fad87a6c6b3b1f310458830c445b1299d84858342c2e6608b306258792c4d3b15390b5c4ea762e661f4a954ec7fd416a9329d8ee282b62453b1e270a9385c6c15361fc704a38d092513b16ad0bb182d8c605216c30f1385fb42e361f5d0a9d8efa2463b3e690ad54f47616ce0ad9046c87ff416d1391d8f7e85ff41105311d8fe285aa43a8a2a1c970ec5ab413320b990b4e822a2543b1fc50f4285b243dd22c1d848582c2c2e660ab305f58332c403b2ab904d24ffb62ffe15bf0f8b87c7c117e27c516f68e4b45b5a334896f6c3004104a08e30f328f3b253db0c0104128238c2ffe3b6d0adf87c5c3e3e08bf0f248e4b479db1633049982a4c3c4e15270e9385c6c1536099b0fad8326c3bb623f89db6c3004156208250e998c9b4675a15610eb082c5c2d2e1e490f1c85c4412b61d5b0b8d82a6c2c8e24c49936c2ac4104a08e3044283214163e169f0f24878e412ca09fb0efd8deb62e360a9b0b238aeb6184e262899d6c2094771a1e4918d64b6b62bb61ddb054d8266c128e254498d6c20942d5a08e31c96821f418fa1e3904418cab63d8e15c70b8d82a6c3db60cdb19bc4e2b6104e0a27044d85a6c147616870b9d87dd414322b2d8fa8832a2665b16471c8c85c6c50312d2d854d8336a6a5b08250f248e4b6453222f89496c88b44c5a0abd0fa78753c19ee2bcc9316c5ffc2b1e155f0f1f8d0b2445b17ff052b82af42a6d342d841285ab42ffe2bcd055e878f43e7a15bf0f8b87c7c117e21cc95e6c20942d5a17ff0f338253c159e0ccf0f67854f4107a21cd8f2488a642fd92ecd855887cc411620c310fe8875447db20af09e66c30042d5a1f5b056d85c6c2d360b1b0b9d8efa41432374d8b34879a44d713b4d854d8251a569b0aa30bfb4cd36156208e3044282a145889354d8600820942d5a1f650572831dc3ede25790f24858c4113608db0f984c936156208250471879343cee0aef0b9f87924154616310f98858346f1b1f5b0b8d8561a771b16ad047185e0c2eee27c50bb14b636138617629ac6c200419621fc5055687d8c3ffe0b3305d9855cc2ee61df30b0582e2c12561fab04b582bac17d6151b16ba876ac2f5608b30ad987bcc3d160c2b06758586c15962cf51dfa831c43b0a15f1140685f8c179a08c50efe8334c134a1eb50b2c87e741942097904b687ea41302157d1b5a4a036155a1d7d044c828d417260cb90e8e85d0a77eb08010fe282ab43ec61fff0be687d14652a32f50bf182e143afa0899051a857043a3a098104508ff9265eb0aad0efe8cdd419a52cf5865882ab43ec61fff0ea682d34730a3c390bf1831c43bfa0cd3194a8cdd63d6a16590afa8c6525aeb0cb10fb187ffc722a3c7504e687cb43a9a0b4d1cc285f8c18e21dfd066987bd465293c758400832c43f8a1f630fff8a2d46bf217cd05e68f0e418e217e317c2875f46d6a09810f5485e843e2a22550550822cc3ba208cb1f5ac20145d6b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa90938dc30042d5a1e2904948f4e246370a9b0aed8cfca5a37081106484d46e2d520a58928dcbe24458a34e912054c46e53da1eb6908dc200419620a610f3087c624c371fc50fb18232c13d63dab04d24f06e155a0beb0ff585ccc1566090b063588bac17d217e90eb3826a459093beb8fff8308c139a0aad0fb187ffc1326164312e54e7ae12220ad894f5c7d0c2cc531eb8bf48272410020aad0bf482fa43d9209a90f54891aa45d70cb30585831ac2fd209c918354e3ae2d5a1683054185c743df93f6b855885ab411c61edb0f1d822ec2b761e27055382bc412320a9304018997415b20b6904c487d742fa5366b84708cff24cd70801060082b243d92167904c082b4412420b409235ce0ac12d9386b84018336250d72c1d0fe24c1ae155a242b04b64feae179a0cd297d5c25b42fc627ab863582acc3fd52bab8556856ac4f960baa9ed5c7d4c14c52dab90c2831c26b5738150b3d496ae2b9237cb04b64a6ae3a3a0bc904aa8faae194209809755c31c4161209a49355c7c542aa93aab8af085844168132ab8f6d89ba42bb61ddb054d8266c128e1d2710954c2ae15621edb1d508dfca5e5731f305484dcae3b6a08ac9395c25947657171b04fd4acae2c621e8d1bf987fe42e361d7b0fad8226c3e3609db1f7e484ae404235b89f15c22ec2b7625829b15c2d441681262b85568242c2e1617330f5987eac3bd63a0b04b6490ae405608009c15c59ac130215b304d9480ae2fd20be90f648df2e1752098093e5c5ccc15661fab0585857ac7b97096d05f48d72e10ba0a6292e5c5cb412da29cb9359856aa6397340b0b564872e5126172c9f65ca8245d971f6305f58546c19a617e29565c2acc196532cb98de88b2e138a0a929e65ca30c596609ce9a65c3354126924cb85668782271971d290acc4a32e19621f630fff821c4136216e3122549d2e180216ad0fb2833943b3e16fd1f854b52e178e099b0bad82a4272971fa104c04a52e178e099b0bad4852e6b8237d3054d8251c6f81264b97a482a4a74971db50fff4a92e3ea2168d04584892e180216ad0fb2833941269244b9f428232c159608b30ad987aac2f56378b8fa6832b24f173d8b0f5d4ee2e10ea17e10a9a4ce2e2a6a238b8f838f62e1136155b05484d62e4a161e2692c5c56642ab2096494c5c7f4417f1318b85588209411c61edb0bdd8789c67e60a93050c82cec15361dfb04b282714178a0b3905788334410f13f0b843a85f845c85370b9b01828624e17153b0e9d85c6c113608bb0f5d854642b31350b8b238942e2e36153b050c4a42e155a1f630ede85ef410692e0b8546884526c1715ab06564982e2e6631a29d05c2ab43ec615830ec18318a781726930fff4b02e3dca1d549a05c5fb44817164704a385c6c15361ec70a9389204150537f38abd87fe24fe70aad0b2f85d7c12d933f38558820941892164905784d7ce2a320b9892f9c20043ffe0bb51c714c7ce104a095b05ad85c6c2d361e2705fd8c6ca55e715d90eec8573a45e716ad04de85fb440fa17469279c5eec2af61d390efc4c3ce15620825052282bc4122208d90b6c832641532090319d94f5ce1562082504718591c3c8e09470b8d8226c153609fb0edd82aec12ca2081048c8236419b20911040182bc43c8a0a929439c7f143ffe098505a687d842be137b3857882a4c3e462bb3841685f4a67670ab104128224412220af105228259412b2099898d9c920412c921b38488876227d671e3b0abd875a43ff126b38b9987eaa75671539055c4aace100209c10ef248ace3ffe1db512c94b2ce3f8a1e050f5b492ce3e1615b30be54a2ce104a08450668879e27e671fff0f758c64c2bd5273386008591c3a8e171b04cd8256c2a761e9b054883244183229b9050c484ce18461fff04e682a543be926338fad8576c2a4e1d31124082a4c3fa209c50578821144ec528338b238751c2e36099b1f4a4bf4e139a1df49be9c81444d2127d38600831d42d7a2b29054888a8416812dd392e988b8c4b2525d38fe282ab43ffe0c050f028581448a60cad045682d343a9a21530aaa87e7441a628930b99823ac3dd61f430fd14834e104a16ad0bff85a443b4e1f57051b824dc166e15970eab8315c3c92168d13ce8e64c5d9921538fb18272c2b960bcb0b99822cc3d660beb0675877ac2fc61f431ac94914e17560ab30ee58964a60a70b1b064d87a6c2e360a9b04cd87b1c2a4e1d471be048e4e2d1a3603060c4b64e3a9a29689ac9c5d4c3f4525938b8a85552732717ed059e8f33263271733055982eac195a08ad1349c2d343a9a28929549c2004155a15ab05d585ccc15660b330ee58b38a51270cb10fb187ffc2ee60beb13b44dc4e104a1f6304718298c2cc61de90b1187f0c148608f705fb85f8c2d261e430afb87d443f0a0c290f3c829ec2cf6171b044d87b6c3c4e15fb19a489204152609c504b24ff8e3f8617f497f1cab8c3ffd37e38fb187ffc3f560c6b0b9982acc2b561feb1b714d78e3ec61fff04e58772c63c71733055982fac175636e38656822b475c71d4d1f044ab8e195a2cd9045648b8e3ec62aa30fff4b38e7ec6096d0b6e8e38e2aaa1d55064a8838e13ca09809fb1c7b942bba1d549bb1c7b944345276384128591c128e171b054d827ec2bb6356399a4825924ac708950611855545cd20a6290b1c789c3a4e171b04cd87d6c3bb6334905984c98e19621f630fff87eac18d617330559856ac11e61feb1fd1c32b4115a0b4d0ea689da277470aad0ad582eac2e660ab30fd5857ac12da16dd05118298a634715ab1c8a4868e3f8a1f630fff828cc2bba1d551551c272c3b960bcb0b9982acc3d660beb05d5877ac195a08ad05318bc8e3a9a31989b91c22343eed27238ada87ffa764728230abd4ac8e4f861fc49991c32c415621fff0aa682d343c120c71048482bc262470aad05f587fac2e660ab30485831ac12da322385ee8ab0a44471ea7054d82e1a5847270904714d08e697a24809211c32742fd938238ac38a08e2e361fc69811cdd0c3d6d202384168200c6ef1) (ReplayFast.packedGroup 6 0xb0f11d3885ea6bef080105568fbdc172e1e010ed688e5a7def0801065882ab46f0e16010f58822dc2fba37d7191b8272c179617cb0b9987acc2b661fab0ef587c2c7b9527778fe28781411be08b704278de1a7aef1fc510bb87814167e08df045b8213c504d2177840082ab478ee1d6505b282e7c11be16550bee88b8a78ef247705eb82c3c554d2477840089edc7f6e0b970f0088e5a7f6f28270beb8bcdc116d27b78556876b46ec608b7141348ede10020cb10fe28835c150216810b4885ec43b4e1f570beb830dc146e1d37059b8565c51ce2a371c5b882dc6ec63f369c5bc7f143c0a34d7045b482de5e6e3f37919d822da5e6f0825055687d8c3ffe17dd15d5878e4195a08ad0ea68e8dc12da1fab063585ccc15661eeb0ff58c66414c53a378ace8b74a546f2bbb0aeb4c8de155a1d550aaa877942d961ecb0b99822cc3f560d0b04b68317417d137d7855687ffc43ae0ab305d5832b46dae16630ef587acc2e160bcb1f9d4c75e70460b6290ebc2ab416161dcb1f9d4db5e155a1f63048e8264c3aaa1f4d0ae5822cc3d5534d78fe282014140a1d57122b8255a41af080105568855c3aca0b6505cf8317c3abe165504e58772c6aaf173305598e55e2ee60beb05d58e21a42af080105568d25c3f2e0b0f0b878323c3b1e1e010ed688e5c68af233b055b4915e3b1a09c30fa885d8c3f8e162717cbc5c6c13361edb0b6d8cd242c620b3091cbc7f14109e1e050bee88d0c12160d0b058587c2c2e6608b30559856cc2ee60beb0f6582eac2f9630c714934d25e762e0983065f8de1a512f1fc706138825e2e360a9b058d87b6c3ab6383a9d8bc2ab43ec624e70ac18278c152e1737054f854fc157e15ad0bd68bb9c6c2d2e1791f38b05a6c2f1fc505bb8c85c3c0a2be6990bcef9c582e233b05df4b05e100217dd0b31898ac3dd61deb0b9987acc16660bcb1f138260277cf23e715f3c2efc3b1a3a9a91f3c20042fba1663131582fa43bd60ca10f5982f2c2aa93ee7843a88eea5dcf1fc50fff828cc45ce0bbe9573c2674122932e79d348243245cf233b05bb4f39e15360c269673c7ffc162a2fd29273ce09c694e37869473c32943f8a09250b928aae450d60beb0ff585ccc156609cb06358be9a5acf1d8d1db64d59e4d761dd7119d4e59e195a08ad065887d8c3ffe15cd0ee68a0e24ccf1763047a8209c113616869133c5bf43d062fbd1dc54d19e166609b30b99856cc121609cb0b358be9e155a3b3b145d82fa42aaa33a7862e825b2474f08010ad582eac2e660ab3059987eac16161dcb1d9d87554464e17e90ae082602554f2827123d885ec2b5626b316e34d29e155a1f630ade82ef42f7a1de30e8b858dc3a3e0c3f11fd8cc9a564f16c915914cc9e644e1ede9193c200416161dcb05f4832842aa9392784c6881a2524f1de50eaa4c49e49f608009093cfaac2aa93e27840087f143c0a17dd0eaa857042fd132278412878e449763dbb04bb4d09e3f8a1d451a8d4e09e600e37869413cdd1c76762dc713e385dcc678e364693e3cc31c4d8e0beb19e3c27942e6609cb0eaa4b71e155a15ab05d585ccc15660b330ee58fb1e4be61d550f72825b24d8f0801186382fac3fd6173305598242c2d9609cb06598ad1c130130c7865887d8c3ffe2ab91fd14dd1e18d6326305598d1f2568f08010fe282ab43aaa1555064a8328417d215e906528747412da32630ef24d91e10020aad0bb9823cc2e660ab304858272c19660c6b04c08ecec3aaa1555064a832844f75378784008c41c42f63a871ac38e21c2ee6298704794d61e10020beb0ff58a61e2e660ab304e5832cc18d609811d9d89aaa750f27071c4382fac3fd6173305598272c18d630869c43c7ffc557232389843cecec5e0e3f078af2875525e0f0aad1d9d89cea4e0f0aad0bb9823cc2e660ab304e5831ac76761d5511598579412d93107840082ab42b560bab0b9982acc16661fab0ee58ecec3aaa1555115987c5412da15e504c04c01e155a1f6305de85ef43bc61637061f821d43dbe23fb977d827944bf6317b0b5f497ee3f8a1e050bee8e9ec3aaa297b163d4bbee10021fc50fff8c5ec2d7e0a330f0285f746ef60981127dc7c542aaa2d3b04e587c842e66092b0b5a4ddee19621fff0599832cc2e660ab30ad5823cc6af70cad12bdc22b4169a290494bdcc8242b95317b919d825da42f70cb10fb187ffc3f1a084d05964e9ee10020ac10b6085fa449661d54963dc27945215347b8f5c820a248f70cb10fb187ffc3f1a084d0fef82cb453963b3a93ddc25b43a3a15e895ddc21d444d223bb925d8f6ee104a1e491e048df4c6b72164704a385c6c1536095b0aed8e0ea4d771d8d195d4eaee2cea1df4955dc7b242e3132bb928d8fb6c2d06213b1adc4d2ee753a1faa925dc7a6c618227da945dc2ab4121609cb1f9dc5fa43a3a1d549b9dcd0541559273b9159825b276773e3b05564acee467617b6999dc54742fd1233b8ec68a7b27a77255b05564b4ee17d224b30aaa494ee7db6251b0b418df04427727bd1b5e4f8ee17ba09dd04b64d8ee6556383b1d1dc256c2eb6171b04cd8591c3c4e0bc71adc490ee3d5209809c1dc3004156233f318dc82a4419223aab057849f6e16360c9b0b8d82a6c3d8e15271adc4b76e77d2271b050c4976e1802374d0b564a76e3ffe15b504e682cb27db73cdb04714bb6e2d5a16830f418757448452adb86008588416a208789e6dc591c128e171b054d87b1c3f8e15270b4187a0c2ec60b6313adc214c71113b5b8b568238c2ec60b630f6182b0c7791355b8b54878624ab71d9d05ce87de252b7080105f485fa42b5215c904c04d96e128e231b13994e96e1802153b0503830643eaa17550ed08f6e248b70b1b0f4d85c6c13361d47168c4fe6e2ec20a9097cdc238c3ffe0a2d128d85a0c3d0636bd0fe38209c2e36089b0b238789c2d0e08471adc8d6f411ea16530b664ea6e6a5a0b76954dc5a743e51329b8f6385c6c16361ec70ae385c6c1536289b8b238781c413733b906004fc6e3d8e37ad0ae34dc6e3d32)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa91064882784fb820b4135e0c2c6c3d36171b04cd87f1c3a8e2628bee0c300413420a310f988de34141955c1840087f14104a0aad0fd085e843cee09810f2482ccc3e660cb304d98d1742e6608b30559856cc15de090b0b2585e2c1516166b1d9d9a304105e1e850b648ad7413d20b450ed4855e463ba096d0aa185ae2d1831d190b0c9ed0419220811141087cbcd6820b1b0f4d85c6c13361ec70ea38b882f683095b1bd68756ad6832921060052d0610022b690bb9823cc2e660ab30485832cc18d665012aa0c2004155a3b3b191185fa44b560be8a4a0dfc0495027e4132c05850611c220af0f0c5f906104a1e391f6d8caec4a361e830b41859f46d7a1fc7061385c6c15361edb0f138756c76427601234087f143ffe233b19f982ddc56761677055b825dc136e0a77043b82e9c2b2e15b705da87a142d92538115b485dcc2e66168b1fcd8226297032ab939c0c2384415d53818548832442ec208111a9085a2c2e660beb155c8d632cb0308250f1c8fb6c4a361e830b418daf4104e0a27044d85a6c1476173b188d9da062d5a0a1919cc8e5728d030c010558855843ac21f10a540c300415620b913e4058a0646760876a140cf46411c57c81860082ac4104a08510b38878e45f35648184da8e21a890309c30ae38f39c2ec5688185588238c149a1e4d04378270c4ccd7f018412830e44a756f019ee485a0a9e036d010fff5dc0618d615eb3d8059c067e6632633d80cdcec2cc55b01864d8d08c60a54b0184ad8756c2e360a9b058d8a26afa030c011c6482ac2da030bb51553534063f8a0b850ebe82e4aca0317a11ca5514063ec61fff0b2187d342fc617530e96544062dfa6e00b080c2ab43ec61fab05f5899fadc0317e113c587662ec032af30fe25580618021df905fc856843ad15a018ea887822d40309d904d25280615621ec705e385c6c13361edb0bad9b00663720af0a600cf1fc3f8974018fb187ffc3dd615eb183f85ccc15660beb05d58e5fc2fc5600184ad85d6c2e36099b0b238789c178e25bf1adc4cffe4fb629ff0b8d8256c3d8e383b19418d6e253ff1edb0f138e0ec529635b8977fc20943c4e1d270b8d8266c13f61ddb1e7fccfcc12c92cff8fe287ffc170a1d850fa68872a61ff0aad0fb185dcc11e60af30b9982acc2b661eeb06358306c14c6166312bfc790c6cfd397f8ba685cb252ff0825062282b0c14f13e7f84128b9fe3c921d309b3fc250c4cff17e30be1825b254ff0aad0aee85b7412d93c7f8ea28977c4dbe15eb15b482acc76f1307f865887f143dd615eb0b9982acc2ee60ccb15b489b22477f0ab1047182f4c2b1217c492dfc5ab4147a2abe94dfc57744bbd31bf8b238789c49022ebf8b5682a0c3d06165d155fc2cf42fd932bf8b238251c3a8e171b054d8266c12b615db185fc7a6c707520bf84128acfc150617a50632879945e552b3f8f6382f1c2e36099b058d87b6c2eb6383a9c9fcd37c1049293f8add82b62627f1f63048585c2c2e661eb305f5877ac2cc60a6304118288c2fc616431315490fe104a2b6f04714a0fe156208250471857143b8a0af10f6d8776c2e36099b0f638749c79060a829aefc7b6c15e125df855687d8c2cc60a6304a18790c10460a2317d549b7e155a1773047985ccc15661eeb06358d57a69bf17a506328799463e60890986fc2004155a0949043385e5c181e1e0f0f8785a3c2f1e3e5e9eafc2fbc173e2b689aafc598c14c609430511825b262bf085d04b64857e3fa21d889f2fcada42ee608f3067985ccc15661eb304858272c19660c6b1d9d85fa417d2371f04b68cb3c6f952f9f841285ab42ffe1eed058b878dc117e1ebf0e99878e4779d259f8ea985f8a733f15690ffc4a67e15621f5b046d85c6c11361edb05ed88a7c15e12a9f964f832c2653f17b3055048a7e17c2155112654b27e2ee61df30b84831c2713f0aad11758ec7c6e3e096d1967820a26e3f080114d582ab2763f08011891857246f95231f865887f14104a1f630efb87a142d6e09a50f248551411a60b0904b285f8c18e216930b7882512783f1f63180f87d34415e15930f0c8ac9a603f0cb10fe287d8c3ffe174d04f885f8c163208c50f0c48fbe3ea208250e998270c3b1a0cf5054385a1c3d0e09870b8d8226c2d36099b0bdd8236c104e163b04bd82cc43ac61f290b3c827e4167120ef86358ecec45d52f6f8f1d875a46155276f8f428269276df3c0905494adbe12661633054948dbe104a0965053c87be41671256f865887f143ec617ff0b6487a14623a20af0b588bebc17ba3b3b0fd5829ac2e661eb30b2582dac795e0a4b05be87a4c4d392faf865887d8c45d631eb1a1782acc12160d0b14ce8262c2e6608b30f498226418961e4b0f788eaca6d5f0ab10f6d85eec2af60af10e9c8a62a795f1fc5048585a2c3e961ee9159382164134920af865887f14665e3b3b11758c7ac15663c2e9997c32c43f8a1fab063585ccc15661f4b047989b22625f0ab306358ecea7c5f1fc50ea285aa4134a286b05f487d2c4d663b3a9e17c23cc7592286a9a17c32c43f8a1f6311758f06c156617e304798332c118a2daa9de7c20942d5a08e3043e831f43e2608930abb82a0c3c9237d298e7c5ab411c617830fc182f7c2eee28970ec68758a659f0801055685c2c17960be90bf4831742b8209549867c5aec3d76171b044d82c6c3db6155b1c1d4ad3e70f21fc499a7c2ab413960bcb0b9987acc3f561deb1ae5825b2629f1fc5041282ab43ec623b70fe9874cc2cca1e6517c7859b43cda158304f1874dc2b5a17ad05df878145c2d2f8f865887f14155a1f630fff8b03c18da0a6d0ade8778c3a2e0c370b1b8747c187e0cbf04d682b8c2d7e24810f0285f74441e1edf17078272c2b961dcb05e585f2c2e6608b3055987acc2b66177306758332c17561deb0f85832b4115a16630bf482d343e8608b917554b83e10021d550aaa827946ef61f1504c04883e10ea3c0904bb4b03e7aee277719fb82f9c3dae1fef0bcf8297c16be159f1240821d47812087699fbcd7dc17ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4517be5ea26156208250ad28c30a95130c01041285ab411c615b738848220c2cfa4d0904e194c242b4a670905498c1942ca617ed04519dc2416821f290aca831e419ba0af9059c5dc265bfa0ad1057a59c26104a16ad047187f8c138a1efd059c8b6f2a6130ab104128238c12ca084506228deca9a131fc51811876dc41de1e8505598262c3fd64b811a905c4263f8a08250b018d6f4f81230230edb883bc3d0a0ab304798332c17561feb155c82694415e50b10aa285bc470857c09855887f14104a08e325f887c8c2ba617fd0ee9825942d0a0845057899fc416720bb7040285aa43a8a286b15ae899ac3dd167f18600824c4121a3eb304d08f8a297e30ab1041285ab411c60a930601831142aa608a305ae82594199a0af115de85624121969f18fe282814aa8171f18599826cc2e6615b30485859ac76760be8a778c2af4ede33bd9257855bc6180216ad060c8286414d20c69135c52bc699e24d70b978c5d8c16c61f5d14bc50bc63fda171504b6573c618c21de72a78533c610ea32bf19ff553c6151a16ad29b8854f4107a17ed1cec82e9ae1e37f712078543c615461d62b078c21d4707540f1955c9edc2fee315ab05d585ccc15661fab0ee58ecec58162f06bdb8c7d8c3ffe0cad16c9822b2e6e3637129b8ca7b4174d6371843a9fe4477b229ed3f38935c6eea20c01152488b14513a08830fe3991442e361e27123e854a4497a0b40bf38c20043f8a0825047185edce66209fd0b018daf454921fc704138309c2e36089b054d87b6c3c7617bb0abd8789c2e4e1dfb19f98d6f416ee1eb7314082adc14ee167704bb87e842f420981059987ccc19661733045982acc2d161f4b0415856ac2f16152b047982a2c3fd63887155c85e5410aa5ab104db85864cd620a930f9185ff43ba6080304b2856dc3f0a15d90e9c8d09cac020bb6b358c20943ec66b310fff56ac63f8a1f63047187ffc3bb268b10bf18754c179a0a930f96832d4a1621ed504ea854942dd20898b458c7ffc3a9a1d7d2068542c619621fc50fb187ffc2d2617e305e687cb42a9a0b4d0aa9831c42d0a3bc2b598c5a4c2c8a3e82b998cea6c12ee3f1b0441859f4c0621d19057e82004156208250fb18238c3ffe1eb7314082adc14ee1fa10bd0859dc13020b33065985ccc15660c730415856ac11e61feb1c438aae410aa211513148a3143f8e171b0f1382a9c15261d530bf1875343e5a0a351a7c83384178a3d58b018dbf442e3616471b2c9df42dfa31fc72e288a572efa31edb0f138cfcc59f217b71d4d825dc3d6e6281055b829dc2cee0801065887f14155a16ad0fb18238c3ffe09b70eec87e842f4209810599832cc136617330559856cc105615ab0f35823ac11e61feb0b358e21c55723b3b042a90344169a1d4d063885f8c198a1d53054985df42fda159d04b682724163a0b430f428281456b940d1865887ffc146a1f2d04708a412eea30c010b568238ca2a242510b8d8591c513a082705138226c2d360a3b0b438331c2e760a1916ed85a743dfa0ca906618594c18421621057a54546104a08e3121e82bf416c6289d0b238251c2e360a9b0a9d827ec2bb61527050c82a4c2d3209d31e7f509463f8e4c512e28c330c2ec56c51a2909414298a316ad0a9d8231c4eb964518b56897242fda0a270bae85a6c2e760c18a828dde44bf227f013fc8cb59c3f6d5f9184718324ca0c27e60bbc8c238c9e2257110b568238c8322091304a79a6442e725aa10b238791ca942171b044d854ec3d8e16c7060c85a0c2eba0c02b4c8d90442b5e09c316ed8a1f42ec54191a8308fb6c6576251b0f4185a0c6d7a1fc704138309c144e171b044d82a6c2d361edb0f138316c1476167b0ead85cec67e635bd05489a2445bb67680b448c3004149e7f11041087f0415a22bc2bf88c5ab43fc22a9b145953c4611c647112b88c324ca0c25160a388c8b9cd622233b05d35ac463f8a63110eec88cec136d6311959d8c5ec68ae4511328885ce49282326d0fdb59446c8227910a288c8cec2b2d791185ca92444669a1fb6a488c8cec6576251b0f4185a0c2cfa09fd12e487f1c104e0c270b8d8226c15361edb04038561c3c4e167b0ead8cfcc6b7a3b210548832442ec208112408590462c8e3edb0b8d856bc3f8e2d8ca408c7f14fbc21e250592822942cee087704db856dc56d217730fb9823cc2e6608b3055985a2c2f1620ef044c833a42cb17de1840087ffcc5c262810fd085e842cee09b70adb829dc13020bb5059987ccc19661733045982acc2ce616f30b45856ac3ae60bf30bc5823cc3fd63887155c85c34550962e1855887f143ffe1677043b826dc2b6e0a770edb82ed49e02170d35b0832942a4a08051ac682edc2e660aa30b4582264159228b30578858441262098919735ad8641de0ab30479827cc2fe6098b0fc582eac3fd62ab91ac685ccc2ce6090b15428c7ac3ae63b3b0459821aaa2c3086f344087d443ced7e61855885ab411c6253b05268253410de688111338270c15a217630fe38209c184e0a270b8d8226c1536169b0b2387fec2d0e15c704838826c59ba1e83054e82452a0c30ab104128238c2e7249410bc6829342c9a1e4d04a68285c3c2e17d7041b85c3c2c3e179f061f854fc3c7245213b9087d3ca342243d0bb182d8cde4216470b8d87b1c687a1682a8d0c3004b54216471a8585c6c150e1ec70fe385a0c427a1621061087dd2b5432bad054d8571c3d06168312e48209c144e089b0b4d828ec2e767680aa50c30042c8e350b0b8d8256c2a761ec70fe3830642d06213d0bac87f043e216f21976d8b1e462f177218fe282814aa421dd90aec820bc3e5e43210f3b820943c926b40a190c256c2eb6171b04cd8591c178e2e20aa90d2d04ab826120a290c2c6c3d36171b04cd87b1c3f8e1d471812584863f8a08253fe0820bc3d0a16c9107782acc11e60a8b04c58332c3fd62ab904d2879dc3c92345d0577832c43f8a1f63188e82d142e8a1e19063885f8c16322b271b3585d842cfa338b0b6f5ff06180208250f3b87924f682) (ReplayFast.packedGroup 6 0x1f430efe855f42a3a24c2aadcd84042afa4f38a2dcc8b8c2cc649b905315a6e64c160beaa4dcc7d8c3ffe6eb90b99856ac195a2f2304565bae610020cb10fe282ab43ffe0b330ab985dcc125630c70ed5822cc3ce61ef30615833ac2c3665393f1c93ce43a9a0b85113c825b43f3a179d052a8279413021e510a909d66465860c70a79cc20043ec61fff0bf1984042ea61f530fe18208c3dca0a550b908260417a21f41041a828d43e6a0b4d154f594e612861e4330805e4e62e660ab305f582eacf6e171398fff875343afa1e4305c95f8e62afa1d7d308090f629c7308250471830642a761d3b059d85c6c11360a9b0f6d822ec2b7617bb0b238789c2cf60cc70efd8571c67e6091935ec9ea2412ca386b17045c0e63f8a1d7d05c285c6280730b53068487ad2bfb30b33065985ccc156615ab047987fac618d7bd984128791462096bd98b568770c63061dc30ae187bf287b30aad05318318c74160c1d0fa15d7666e461ffeaaecc209411c615a5274c5e766530609c6acecc2ab4112a15550ece877d2a3b339670fff58766104a08690b6283362bdb30b33065993b662e660ab30ad5823cc8db31feb1c435eb6619a21e08ad6cc5ab42a761fc7050c85d8c16c61e9d1ac45f3663ffe088d1a4a93366e8b20ad53c6c55366c932509904329b262f1b329ed1cec83004104a16ad04718e40c6e163603322c83064ade225db0f248d914655a33790fad8236c19b6171b044d82a6c14b61e3b057d8561c2f8e0c5b06638756c3bf6565904b290564168271598bb4854a42eba5a98a0acc3004156215810f5085c4418121fe0ab2cc300411c623bf312c825a42b421da104868274c2b456259860082ac416821fc10b8887a241a21745994f6933c42fbd64599cec8d80c72063178ac2cc20943c92239319968d9146e162b791a428ece2bf336499284c5be663bc21e08a7ccc2a34ede17799959f87a0aaf33096533ccc27ec3bf6171b054d82c6c3db67399866d8ddf2a7330aad1b9d8b30cee020a6305f4936662a3a315ebaccc7f1411c21d850af8516663b1a5168bcccc2ab42fd20be914ad87724d651519985a9833e2c333098d1abe8e49afd335f4905499ba6615fa66b0a74cc5664138a3c82ab4cc31e415a21f28a34cc26346ef97a99847e8e32ab53308830f2987bf2953308250fe38309c2e360a9b0f6d877ec6ac56c99841282e94669227631462592663eb616db0b8d8266c2c8e1e270b13881a2a13324850f98828c455522fa910345bc662c8e09470ea385c6c1536099b0fad8576c3d363cfca58cca1ac56ba295aa98cce764f6d16319860082ac4104a5d690ab08758416c20c6705f38585c3b021f810bd39e3a4b1d21f69300c9eda42c8e1e4704a38551c2e36089b054d85a6c3eb60c3b0b5d829ec13f61fc7049d876ec3af61527063d910643c924ee8aa0cc2a8c2c620bf8a20cc20942a8a15a505d29e6a4d052442924f4580663f8a0825108a898a46cb21fc704138309c2e36089b054d878ec2b7617bb0abd828ec3d761dfb0f2493ba42a8a15a522f487d9c140a49e8a2f4c7d44688a0b310b7c82ce293d31fc50fb38b8742ace20ef0f4282acc1996255ca774c7f14104a09650b4292ba419ce08053e748f47295d30aa30b1882fe416621db90e9c5f3a63f8a1d451f1785aa450d62ab905f48c4bc3fd578e9b474963a69ad21e66b474c7f14104a15d90eec82d9c2ace28833db4898a43f8e5b690b8d877141006293ebdb4c80e42d595b69847187f1c104e171b044d8789c3d7630950549575a6bcd251690b3b535a6157a29ecbab4c2ac43f8e16270b8d8266c3db616db057887544166151698b5688cec2a7a083d17fe579a62d5a4ef1301482b742a7a083d0bf68591c3c8e09470aa385c6c11360a9b0b4d8256c14f609fb0fe382c9c12761d7b0b7d85a9c2bb61527063d8e764156e08770f5b9e8a4a15270a90adb9aaa42a8a79a905db85aa417d2090b143585ccc1896154b2ad4876dc127209c30fbc82f0c3ac555a98fe285614130a61a8bcd4c209411c609c5055182a4c19861d62b0d4c32c43ec60bb733948242c2e66177305f5831c42fc67aa984848754c2f896aa98fe282094a9521d390edb9d2a4176e1d45211485a1479fd74a9855195802a953082504718270c3ac61f2305498311479fd70a98fcc9bca2a1531fc5181182014138650f105db5bca6ee5233f32f445dca63b6e42c9319459ca6155a295b05f48c88cd65309b30ed4856cc2cd6096cb194c7f14136e1e85117585b24156617e905458262c17561feb143587864564e2ab90aa282c642ec21fff19f982a4412060875053b8d3e417aa1f2cbd14d2b243f895a298f91820b410621d630598875d42c19422984008ad7450d617e905f485724487554298551858c42ff144298fe282014140a1eaeb414c270c3ea2236f0eb1540a670d60a92b014c845477b228c52de48cd24f7921e270b8d87d6c6ef947c992c582092f7932485103456f263f8a0ab7043b87adcd8a23f1b3da0898a43f8e0827061385c6c11360a9b052d87f6c3c7608bb0bdd855ec2b0e0b4705638789c154e0a3b0f5d859ec11f61687066385c9c3bf67cc92564c57643bb215b704db90b2667e65c48be64c209411c6087519f9829dcef125c490a8c856dcae9209c30fc282594be920a93057e92fc411055f49855882094178a09c51da155d2615621fc504128238c60461d390edb9052412ca168505228591415e20a93041687c8c68f2560105db875142d523e2f14358aae417d209dd18915052618020ab104128238c2b4a7249054982f1415e21de1170e8560494930d110b885c92615fa3065184a909262b3209e10454571261562082504719c1242b4a1dc50ae282a4c15e20cc3057e8c412e0930ab104128238c12ca0a450b229be2615e2202305495de2619621fc50fb187ffc136e4a890fcc97a2460461db7107785b243d0a0ab3047982a2c13160bab0ff58786455720b190b8c823843afa0bd5063885f8c3f9a1f2caf44c209411c609c33d4482594a612))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b040a85eec2b0e0c470b3d877ec1682096505189ca52a0ab0c010558820942d5a08e30bff822fc73b239031b22822c46e2a2f490fad8236c19b6171b044d82a6c2f761587062382f6c2cf61dfb04b295254e52a0a310418858c416820af1059c8ab6c10f20a7905aa87f04165215c33d6c85fb415261e750f2e92a5617a60c0cb94ac2ac411c61fff051698254152615c311b7899a412195495860085ab42d2a1e950bf682d043b863fa4b84ac570c119a0af4b04ac238c17a609d3048657c56113a1e78b78ac56d42bbd4f159cec8e40c6e2a2021143c51c56104a0ba519a492a643db615db0b8d82a6c14f6087b228a5745618020a3b0f5d82e642b321fc10454514563ea209c30eb1829e415460b38b88ac758c2db6099b0b13504563eb664992f0ac5c6c2c8e7b68a70acf8a41525761584718789c60fa36aea30ac2ac4104a1d51057887b1412ca1dfb054d8336c56f17c158eca82432b82b08010fe282ab43ffe09250b928aae450d62b5d05f587fac10361733055987acc101609cb0635883bcaa823b3b0bf482fa4713e092d35f2d8f942b820bc919d387952c7cb080105568260410520ca10e8e87952ebcb17e1105f557962dfa3b8ab2f2c2094136a66a5373292214edca6c65055b85adc6f0e7b25153f87ddc3a6664f8bb72c2ac4104a160f063b9ec9415ba2a7f0f248337c3a661d8d2172cbd24d20a1fc70b1385c6c13361edb0b6d8d20a89cb08010600832c415620b1b0f6d82d0415e2092104848260450e60c70a7b2c30042d5a4965050c8306478b24d650b8d82c6c3c7656f112ed82d042ed21621046e82d529acb08250fad82a1c3f0e08b1052482124648a7d00a4b2c54ec2e76171b0b4d87b6c15b65e6599a4822c2dccb76652732c21d43b3d7665b632821d414ed66658a9d82cec2e76171b054d85a6c2c8e1e270ae38289c4a922c2304415b19610ea6464a632c8acc2aaa1f1532425919610020aad113490e9412921d4904879d3e44a8670a5041287924722a17ab0ad982b2c3f8a168d1b8599164665a36031c8188e4c4e367144a1d2c3004104a16ad1bc3906946e8e5fd93d928a9fc15ba61a50ba4833dc189e4d05050c586968b8a6524a0d2c343c169e45c538529ea94b90a2a7f3352c7eac9db20c6abd52c7f14104a6c850bef879242d1a585911c98dc2c665a36031c8185f3c4e3656f112ed85ebc2e5e08ef0f4293002e14b25bf0b238251c3a8e171b054d8266c3eb615db0f4d8cd242d1a377cbd92c2ab43ffe37472fec8b71c195a08ad1e0585ccc13963ec6b692c2ab42cc64d990531554961286096cb292c20943c926925119d8213ad24b38271c8a82eac15661dcb3e12948942c8e09470ea385c6c1536099b0fad8576c3d3672250b468ccb2e44b469904e754896844a619904e7508962d1a4cd8be12c2004180216ad0f138549c2e360a9b0fad854ec1936094723e285954427209e50ace826042fda092105a093914139e0a8d167c51f1610020c01055685ab43e2a171504c0825b42e821fed05a085fb4cb8a09cf05468d562cb8b09691df4517163f8a08250b32874cc490217030f138549c2e360a9b0a9d8326c128e78c5042785f7c9e02391504e785eac6b1631791df48b76cade215b304978976c2ade16af056587a145d6a1deebc62dcd143f8a090f1bc382d3c6b1631791df48b76cade217cf12ed85ebc2e5e1e85047787514980209a51a5d8a9fae68b37473a7c8e45410021fc5055685eac2b660acb1549875244a86358b18bc8efa45bb67145ab7882bdc4bb615f70f7b87a145d6a0bf6a722c54a46b1576458459832aaac8b09cb0ee5919162e660ab305d587ffc3b6a4b04b922c20943ffe1e491bf482b7412aa09cb0ee585ccc15661db51cab51116104a1e39041299e14908b17a5063287994490231f30a938749c1536099b064d8776cc1e16785925d8d8ea8f0b0aad0fd482e746b956b858ae182a4a970b0c01194d92c043d06168332c287d54728a1755040a8d60c3a8d658585038581c3c0e171b044d82a6c16360b9b0f6d82bec2b0e0c470b2382d1c158e1e271fa18766c2d0e08470663877ec6fc972858fe285b3c177e1e051d055f2163b1a6c50ae42c8cec2fbd6c85841282634a9b174858f25822cc13d56485840082ab41302096d153f8fc1a910b17ff2042889a43e7d60858f1c8563a810b22690bff8263c2e3e095f041285ffc14727b04a382c2634bf317b059bc382b3ab60b0a19138d83062960b177305f58e21aa60b157b0ebd85c6c1136153b0f8d8d4e29a0b1d333a82c54ec2e76171b0b4d8789c144e6905847182a346c917105847982eac3fd651d8a082c2004155a22b30f8a891aa9c0b16fd3bcc5d81611660ab30f5582eac6f157a05865887ffc14560bab12bd85f52a40b0875195f896fa840b1e690bf65f0163bc23094ae02c300416824159060c5d01685021e82aa02c20943f0a0c290acc5e016151a3dc9378085d8c3d061fc7067e85c6cfff308e30ac38789c7efa0a92bbfcc2ac4104a08e305468b82c518a1763114e8cfcc3f8e0827061385c6c11360a9b0bdd859ec2e4e1dfb04b297d243d8a0a93057882bf4f7b151f98aca82432c3f30abd2678507e6162a3ae8bf7cc2a345c1628c513148cfcc3f8e0827061385c6c11360a9b0f1382a9c2e4e1dfb2e2450be6146a0b4d0ea6831c4807217e2ba7cc242cf1f20b0ab27cc7adc89f30abd27cc5e3e62e660ab30bb982fac175630c6a87cc97cc12d960f98bdb9b5e281f34e3912df8591c128e15470b8d82a6c2d360a7b0aed8549c18f67a8919f98f5caa6f30aad0bce85c5414aa16d50b5a5b5e6174e5578a6bcc7b942afa0834aabcc20043f8a0aad0fff826dc12ee0b770fbb82adc10ee15970b3b829dc146637471f998a9fcd37245b90f92828942a4a16051bbd9edc42b561dab05d585ccc11660ab30ab98222c3ce61ef30f45830ac19d6161b0ee596ee43a9a227904b685c5414aa09e504c0879442a421d213acc88372b7730aad0fb187ffc2fc60bcd2adc87e8c5d96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ad047193eb4db5a157104849d8b418e21d8504d2965b4e2da17830bb18589c133608310fa885b6c1661596d8b568238c2ffe5aacb8b6c5ffcf4da616db1d687ffcdcda5e6d8eda98c62dcdb0c010b5687d9415ca17810bb688fbaf4db0c010fe285ab43ec617ff0fff87d2411920cc90ac79f4b42fee7ce90ba28786413ee17e3369a8d9ac2e9a171b068787b1c3f8e08750bb19b8d43d054fad841285ffcc10a73acb3d6c20942ffe1e39045f56eb6104a17ff0f1c87c5ae75b17ff113498eb62abe233aa1d6c20942ffe1e390adf5b6b6156208250b568238cc35a17830b4b85d8c3f8e4a990b8d821146bbd61ad860085ab4ad5a174906648299c3d1e572cab56c5ab411c617ff295696ab610fa0c7d045f91204110552ad860082ac4104a17ff3b9682594108a70ad0f20855843ac20b610f8b876043f026018b856c2ac415e21edb0b8d87f1c2ec60bb90bdc95cb2ee5b682d0efd55cb6e65a1edb0eed85c6c13361fc70e938e7f2e65b0ab1041282bc4108a692cbe96c20943fa2592d0abd85c6c3eb609fb0fe39e8b41661592d8fe8857e2d25b0ab105788554410f20a7b0b3d85c6c11361e2704138e7f2ec5b0825062282b0c95321762bd16c25943f721762b516c2ac43d121689064887cc45a5a1d5abe16c7f4440061f30b616c7d44d1014c2d8fad85b6c2e36099b0b238789c2c4e3b5ab416c2a6c184e2d8cb816c3004156216ad047185e0c12de17630fe38589c2e36099b058d87b6c2db633492ce652f362d5a163d0b9e85fb2c79b0c0105588591c128e1d470b8d82a6c13361f5b0aed87a6cb39b1f3104588554416a23318a8e6c7f142e720a050f4285b24f29a0add117585fa41566090b068587c2c50d60a8b04c5826ac17561feb0b99822cc2b6609250fd58792c3d960ceb0be598332b19b095b0ead85c6c15360b1b39cc58336a41a3a4b33a65fd3618020ab1041282e442f221f373f3a59d36155a1f630fff9d534783e1f2d046985f8c3d26097d04dc825b4556617150f2a5d536eeea1d7d0abe8750c5339794d85588209411c617ff3c26859343c2e083704478217c147e1e3f0e9f85cfc3a661fc504129705441de0ab305458262c19961feb0f1c82694809a0b0d3e42821d42dbe777519265e1362ffe7f8d066b8283c103e1f1f16b38267a809b3a4b18a75fe362ffe678d0a9b8563c2abe233b0edf59e362d5a758d0f76827b43c6e1ebf107782acc5f3e08f305d587facc9020b0d14f65d636180208250b569dc34cfea0cc905338215c3f1e0c4f0e999fa32831b16310f985fa363f8a08252e0a883bc156608f305458262c19960bab0ff5878e4a41a09a50b3e85514b11a65e5043a82c341a1e77750bfb8ad34ba6a5418ac46c7a0c138e1dc7044d85a6c11f60bfb378682c347b916f0d8fff88c7c6e55770d860087f14104a16ad0fb28239415ca0cdf0e999b034b82a20ef055982a2c13160ccb0f1c87924134a15452906859f43d0609c70ae38771c11360a9b0b4d823ec2d0e0c2705fd825943b1a460d847185d8c14a609450ea88c6f43ee9520d95938d4843c321f9939c0895bad81b09b50fe29705441de3787055982c341516098b066587fac10ea09a50ecf9ddd43ede1631055182d8c70461e0cb3fac7f14104a787504da999d4caea0997065b9705441de3787055982c3411e609f305458262c19960bab0ff5878e410ea1e4904d285f7c2a8a77750ef7858c4692a52f506289edd4166616b30b9987acc2c960a4b1d5954bd62d5a08e304588858c3eb608db0b8d8226c2f76157b0b238e00c2e4e1d39055482fe464ba09a30f518290c2fda0a930bbe942c2eeeb1fc50fb18c4742e8a6734bdbac209411c60c510ea885d4489ca171b0fbd827ec164e096504a290a0414a650b0b2bac3004156208250e999b9d41722179104128de1c161a7e758f249045416616e7584128de1c161a1e39318c599d6104a16ad047185e0c3f0616970f9b85efc3a6642758ab187f1c2c4e171b04cd82c6c3db616db19a491a62f0eb08250b568238cc76a17830fc185a5c3e6e0b6d040985efc3a66156304138309c11360a9b06638571c3c7228970f7e87a0ac76b0c010558820948b6a0b91065b874cce66a0b0d3e40516d618020ab10fe282094d96a15610eb0879c4132e1d332e0a883bc15660ccb04d285514104a1e390f24822442ab6175b18f98226c133608fb05e39d012d96b3a4b113482094b82a20ef1bc382acc161a0a8b04c587924441263191f738df4c2fbe1e830b3e8ac9cc2823520b39ac7864e07217e2bd9ac261418e15b359e048852ad66b0a51143952cd62cfa31cab99ace92c762d533593148f90cd20943358412820e48a695d359d9182d8ada6b08e30add8789ca05155358b54828446d29453599f982a4419226935860082ac413c21de113d082d02826b1e2705539d8d2bc6b0c751ca25b8d61486167d05c95d8d6104a08e30fff85a4c3a9a0a930f9687c8c10061dc50f6685f4a846b0ab1047187b6c3c4e0aa737c45d0d63cfa0b92aa1ac288c7a760a62a21acc37417817835865887d8c3ffe17cd17dc5c0d64266096ca81ac2ab43ec61fc3061197f562fc6164304b653f56155a257f0fb155f5612ca67d584128238c3cf208790ae188b2c167173d5bb8487ca2a7ab1fff0ada85f7a87ab16ad049e822f42fd96dd58fb187ffc195a299904565975670766f14a2eac74f42e061e030681830f4639571d592408789c2a4e171b054d854ec128e2ddaa76ad795472060c0105588209411c639d91b22822c45e921f5b046d85c6c113617bb0abd8561c17b6167b0b439f9542f4a7d5535aa82a4c2da60ad329aa83034146208310b1882d0415e20b39043c829e43f821e753d6c5ad5611c617930fc982bd2a6ab08e30b6982b4c12197d55860085ab411c61fe5040a85fb416820a3120aa82ce414f215c30aba82a4c2da60a0ca0aac268c733d7e55ab2a94152bcab39031cec822c46b565494ab2ac3004104a39d91c81822c46e2a2f49101087d6c11b60cdb05aa85c6c1136) (ReplayFast.packedGroup 6 0xc930f0b820dc12e21d7105098784c3cee50fd0f248ccb44c525ad904138309c144e171b044d82a6c2d360b1b057d823ecdf871dfb0b9d8b76cade20945193451f0e139a0b152cec884e2d78708250bff878e414720aceb1e1c286418327dc3849490812bb871f69266187edc2ffe59c30ebb820943a661f76ace1c7ddc3cee1d970bff935f43aee17770abb820943c7216b70fff85e9c18ee46c38eda979a2f5870825047182a8c3e460b39054983114ad32297ebe61c2eac3fd65e9cb661c967c15254cc3860085ab4a39a53430ba487d2419921df706279baf4172a1d8d0fe29def4100a17f7041287924569a16310bfc855ec2e361f5b053d87f1c85f95343841285ab411c617ff33be9890c2bda17830fc182c4c2e2616970f9b856fc12de1d333f2182e34197a702cbf21d590c9e0243ad05ef821d4639d56438fe282c34ef7a1d63040287f1c2c4e1f5117cb857bac48708250bff9b60c3e2e15370f8f8557c3c7e08bf0b379de0c3cca243f0f138549c3a4e171b054d8266c3eb60c9b0eed91a62ef070b95041287924eafa1fc50bff82c34ef7a08050fa88270c3dde0aa3388a822c2db0708250e999d80c136a0c75055887f14104a08e3388192a0cb106088505428279c19ae0b1f0ad7876343c9277bd1a2282014f6d2279d05b752a0e156208e3052687934147e086f1bc382c343ea209c33616823d4f6d2207d05435620e15621fc5041285ab411c61d8d368182c5c3c6e1d6d0609829bcef7a1e49043a820142dde1f5104e1858c4154653ed0eb19937414e27568b681dc3f43e06153d3db48591c2e361f5b061d829ec9dfa6318b881c20942fce09d7040f8217c175e378705869e3f2ec07226917cf9e80c103e64fcbd01c2e543b1a08252ffe9880c3c927c02b101c2ac48bfa08e2be01dc3f42a7a7b690b238251c3a8e171b054d8266c12b61f5b061d829ec2bb61e9b38fe93bf48d315ffd85588209411c608850642856bc3c92096504fd877ec2e360a9b0b238309cf6d22d8cbefec79243c72096504fd85c6c2c8e7b6916b3517f62c9a1d8d0fe29def4100a324cb8fec3004156208250ab087584b75a1e49044853bf618020ab1041282e442f221f9105c08555c3e521e490b3c8258c166142fd8fa88270c16621d6304fc859e2e9fb1f5104e1879e2c9fb09d7247e82ebaf1fb6e6d0432829948e2948fdbbee82092e1fb7f4d119d543f61546163118eb85832fefb0ab1041287b6c3fb60af10f628857acefb17ff066f85cfc132e156f0edf8267c3d7e0cb70bdf975f2fafb09fd0b2c575f6172a557d26bec2c34eafb3a4b1bc3555f63f8a77bd0402877bc104a1e490f1c858c4fcfa24810fa88858afcfb1f512f3ec2ac4104a08e329f699e642c622163059887d6c2e361edb0fed951f412ca1ec504e291e7415e20a9306669c072a8fb0ab104128238c2b4a0c45042282a4c15e2082d19c287b4c7c5217fd0b088200c5edd77bdae0a883bc156608f305458262c19960bab0ff58786c2ffe66bd375e9a6f42b7e1f170a9b87c7c2abe1e3f045f8b7b43b7d69bd8412874cc2e7e099704cf87afc196e17bf1a4a5baf6104a17ff0ac7874cc189d66bd8600820942d5a589d299e85d2419920a67042b8283c111e1e8f0fc7877dc189e1e4905588238c13861f510b3c829ec2cf6097b0b8d8226c13361edb0f138236c104e098705988758c101a1f230418823d44cfa0a92a99ec2ac4104a08e30bff984f4847a088506428207c163e1f1f0b4f8267cf6d21e390f24944f64e561646b09ec2ac411c617ff05268793410be0a3f0f1f874fc2e7e086f3db48591c13861f510b8d82a1c11e9423d860085ffcc87a15410f1b854dcfe9a0cb6b21ec5ffcc07a156f0fb3859bc14de0baf04b794c62c07b08250bff95f742abe1f5f066f9df763c926e6cabeec5ab411c653dd0bc187e0c2d2e17bf39eec9f143ac553dd860082ac4104a17ff20ee855843ac20b170f8b8265cb75a7b690f248591c2e36095b0448826d4c63141dd841285ab411c617ff39ae822fc3ada0c130f5f8be7ccf5a1e49043a87d44138653ed33cc99374108a481d0b8d89f142f766828b26ec30043ffe0a2d045887d6c11b616db0b8d8226c133617bb0ffd85a1c108e16270b668758c15ea0aa3048a82ce42c421678b9aec209411c617ff312e876fc3c921f5104e19f974188a08b10fad85b6c2e36099b0f138589ca2bb0a930f918758a82bb08313e805f9762d5a1f5104e1822c44f8a08db056d8758c1136169b0f2e859ec3e8e5f150f5e58976104a1e39041287924e8ba63cd3db45d17619621fc5041287d8c3ea25e9d29f699e64c33a09650aa2826943b0a0b85063885f8c12121d53340e91e76156216ad047182c6c14b61edb0bdd82bec2b0e0c470b238789cb19a0af133ea82a4c113a15c30bf69ea2446de095d179298962c33b0825062282114dd395e9d9d258e21add3b0cb105588238c3ffe170d045887d6c19b6171b054d82c6c3db61fdb0f138756c3b6a0af10549983c4121208311f14938742fbd589d865882ac4104a08e30bff87ffcebda0c4f066f85cfc132e156f0edf8267c3d7e0cb70bdf901343c921e390b868fb9c2fbe53d50fa894fb4f43a679904b283114108a08b10fad85c6c3db61fdb0f1382bc41526090904188f8a49c3b0c7104088244411c26b610b575e87619621fc5041287d8c3ffe15450ad2826943b0a0b8506389e0d42fc609090f968754c2a9a701d340ec5c6c903b1f5b04585c07611c60b1b0f6d85eec158e1e271bbe99f5415262689046d8570c11367a89051d85a1c60ca73d4a9f6c29ec2cf6171b044d82c6c3db608db1bbe5d7b6104a17ff19a69fbb42cde0a6f0aab821bc3bee0baf04b7878e4b9d97eedb616820942d5a08e33c76856943b4a0ba52cb692bb418863444a576c30042d5a6ced3e768332468897ced8bff985b2b9db5e6d0fff5b3b618020ab104a0855041722179137b65e3b618020ab119f493db41282154105c885e443c6e1f3737b6d30b416614f6d865882ac43f8a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb17051b878dc151e151f052f820fc157e1d6d0fb69fecc157a0ccf1d25855dc104a67ad17cf8792410ea09df203982c34a7da679925798e40c15621fc50412988cc6c8a27c50fad8236cb19a171b044d878ec2b7617bb0abd87aecf8e66db30517941cc3a720a6f2e8a828142d0a15a505229506415e216ef3e748e7ac195d4af3865882ac4104a1f630fff9548c10aa364513e28e40c16660cb3234c963342e660ab30fad8236c3e96082b0ad5823cc3fd6171b044d8aae43fb61e3b0add85eec2af61ebb3e399a5cc145e68b10bf182f343e5a0b4d3cd9831c49b460909053782bc4108a4514b4b9c2ac43f8a08250fff941cc3a720a6f2e8a828142d0a15a505228ad74a8320af13cd985bbc10621f2d36d187b3443660caebe39c7f14104a1dd90aec828bc195e50730e9c974542b4a30f3132e9c1cea8320b68a839c20943f0a4514a039d7e8cfcc57fb3b7d9876342aed6fb38abb99eb411061ec70ae385c6c15360b1b0f6d8336c79f973b3858d87a6c2e36099b0ea396b62bb6715b5056f5b6ce3a325dc2a6d9c20043e8265b2aad9c5c84156965b3866087f528b6716c9058c5e6ce19621fc50fb187ffc169a22c2a8d9ce7143b2d61b384e2830b283670ab1334982c3444d26e93359982dc42ee24122a359c784411a20b40ad59cfeac3ffd6ab3aed187f1295671f6321598238aa5671e311f1058ace2ec215f0a159c789c826a6cc2ae59c32c43f8a6da32a9a9ecd2a9671fc50fb187a149b4616c936d1826e42e8a1e190bf187a4c564d7f33bb1a85f8c3aa60a933b99c330cdd315733bb1a85f8ace671fc50fb19368cd1626d32b599c2ac411c64533067882214190a169f269987edada6717450bf1534ce104a2d670f24944f4f6d145338b568238cbc6617830fc182c4c2d2e1d631abe85ddafc6772330412578ced7a61e170f3b908ccf6d216470ea385c6c13361f5b0f4d988cae4671f850fa8829e2c4676c330412508ce104a6bc126199b0ce3c925832a619c7d6c2db6171b04cd8591c2c4e2628ac19c300411621f310ba8940ce14620b40b019c2094665a7bd313149dc8c144e0a9b0b4d833ec3df66fc2bde9c90f4665a2628b5e9d0f4cc7a64ef128b487adac7a758e90bd350f4e18020ab1041287da4d3a615610eb085e9c3c921711327188cead3a7459905bb93b4ae3a71e270a9385c6c15361fc704a39eda4a6694ed384128238c174e08770b3b825dc156e17b720c98315410aa5523059987ccc19661733045982acc3e96082b0ad585e2c11e60a8b0ff58aae4e8a61d190b0c9314c107a153d3db48591c3c8e09470aa385c6c11360a9b0b4d8256c187616bb053d827ec3f8e0b27049d875ec2d4e15db055d8549c18f67a2919f9971242b6e151927298270ca9521f853f4c5394e104a1d39292982594d8a679a9058182edc1922081111605494e104a16850ad29b68ce9520bb6b629d092417314c53b9b89b142e8a71fc504db87764b0a6737127885614e19621fc50fb18238c3ffe153d3db48591c128e15470ea385c6c1536169b04cd8256c18760a7b0fe38576c2a4e0c7b0f4d983c414ee68b10bf18754c179a0a930f968330c169a1d6306389eb0c198a4da30edb5064e8d861ffebf49c2a4cb4520af0b749c5a443b4e1f570beb98d8acd27401311348238ca5260b130f6782af482255293b6099724c3c2e08372d095724ee1260abd3db4888b43cce0947054d8576c3d6e1d8d19a488a62e1274093052b88cec3d6d4093a3899804c46755f138ff59328ade2709e50fa0829543b3a4aa3217c51c4e2f4e1d9727cc56c4e19621fc5055687ffc10662ab905f585fac2e6608b30ad5854ac195616eb14ed8b39c17ea38d90f688342412461d9d29bc5044e2d5a08e30bc187e0c2e2616970f9b85ddc2ac61d8d13e25684e3e9e0abd0f3b87634787a4523121e898a2f8270a150af0878d2d8270ab104128238c110a0c8504f38335c2d3e094f0fdb87634157a7f22b009c7634a1454013b3f18745c2c6e1d1f061f832fc8b320976b3f1d4f8c120a1ee7046b8587c193e45990bdb54f8e8bc6178d050b85f5c2e1e179f0a9f9d78eeafa55231d2597b628bc751e3063387e5c101e0b8f22cc82adaa3c73a4b337185b9c3eae1fef0f0f82a7cedc7757d2f6c9548acdc753a311349198ce6c644e306308769c17ce1617054b85a5c2f4e71fd2a9197f646ace64e3af0a8256a89c740e304c18325c166e0b5f049f9f68cbfb25522a071d3e8cdf467fa32a789548c16660cb30b9982acc2b5608f30ff5885ec710d7363a1b18769cc6c70b373fd150d8e9ac60c6105f382a5ceaf94d63af319be8cb9e2080105569d5f43aca0b650bb282e7c120217013922821dafcc778630fe25798e3f8a0983064b82d7c127e786318e75198ea4c66c6304c18325c166e0b5f2e315498e18c21da705f382a5cb8c75fa33abe5b18ee0c67fa337d191664174e08773abe5e18e9e0237470b528ececf6497063a7d19be8cff4654f12fd15fe8e8b321596afd1d5e8caa456fa3a2cc82dda9f47087721d198a02af470b33065985ccc156615ab047987fac42f66480a9d1c765c3b1a7f4ca1d1c7634a6317da3a1d68c73abb4716a52e0a5b68e7d6a1fc4a6d1c7f14140a276eaad1ce8042a761d3b059d8be042e36089b054d82c6c2c8e1ebb0ead8b402bd47151905789f014152576a38a9d82cec2e360a9b0b238b5e2b547468130008205a95470aad0bff8207412da2fc30fee5f28e3e320b190f0e82df299472ab938825d28e10020aad0eb282d942ca978a38e9593b642e5568a3843a93812914755231bc35c28ebe460824a851c2ac416e217713d915fc8e3c925f2399968259450ca7723859d8309c77d24d23050c5ec8e3b2e39c5333287d6c2db63be9050c85c6c133616470b139348ee5e216acba91c2c545ed15523b28082002ca470cdb0f985148e1562082504719d88cb4460ab13f1182dc482477f4d0ecb5f88e53da17a70fdb913e29c4747c30fff5d88e11c60b130b8985a5c3e6e3b8cad11c59343c9a) (ReplayFast.packedGroup 6 0x9b532ea521ee3c7a1f3d0bf6541eea9661e850b648eacaff7716471d228aaa2df770c01041285ab43a66560b0ab287d9411ca0ce505728779c2fce16d704eb8583c2fde081f0fcf8217c2cbe1e5f0baf87d7c2f020a410bb6833b474961e39254d9be6c15ba0abd05818240c3a9e0c7727329aaec161a4072b55dc7f14104a08e30f249612c3a3241cb05d7828149276552317a482ccc196617330559856ac3fd62ab92d9d82cbc2bb2554b05499d6acee66089b05938236c2e361edb24cd56ceefa76171b0f6d92acc9336773314c18236afa771f63047187d6c164e499b3b998276c1526089b0ea985a9cae65493baacd9aacc3f8a2f492a1d85c6c3db608bb0bdd855ec154e499b0e9c8236c19b6089b054d828ec3d7617270efd97124165e15190aec98eacd8a5543b8fb18238c3eb60c3b0b5d82a1c164e499b045887cc4115209db062885b4410621631044d87dbc12761dbb0ec38291c2d4e0b69322d9676cf332439b048582c2c2e660ab30bb982fac19965cb32fcd5676e10021fc504128238c2c4a1d250aec82cbcfab6173305d98552c3f560beb226d82f0c3e460cf90549876a411d215a90b229dccc4fe609810bcc876ac3dca1761221a5136e10021f63047187ffc145a0c0d0eb1830b414861d5305e985f8c2db276350408876ac41ba08b30f798792cd66a09b904c0823a43e2a0aa0beadc20043ec608e30fff828b42de6164b0ad59d8d4d4b60c0d0eb1830b414861d5305e9826e42fc616d90ae4823a42fd6081104c0822cc3e2a329eb52dc209411c61fff0f3187c8c2eea0a930aa6859143e5a179931599e0d2c8b71fc50fb18238c16660cb333cd85ccc156615d90ad587facbf377f3305975be6e151a719aa7cdc59d49c45779baacd8bd24d209679b8599826cce3e217330ad9876a41216166b191189fca873715ab05d585ccc15661fab05859a7c2ab371fc70b1385c6c13361edb0b6d9266e69060ab0b8cdc2ac4104a0c770f2490b92fd3709a50ba68b60add371d730ea58c162ed37082505d28219466924a990eed8f60cd2094a9b8f3f9106c3a9e0abd063b876348c36709b0ecf89d2cf1361e833e8d85a0af13715c7250082a6c10626522b84dc2b547b926f010f419ec6c11c62f4921289a4142e3638ad0b299ffe2f63708e3057e8d70415360c2705b187c8c4c95431b9c6187ffafa3708253c02833f413867ff90b8d830ec2a761f7b04fd82a1c3f8e0ca905b19a41410320aa304938226c1276176905ac9183412c9461b84128238c174a086519a492a643db61ddb05b185d8c2e36099b0f638749c3d06275b0b415106e3ed249eb0412831dc131a1e4904719362c3b3e584b20e58f724de021e83057e9ffe42e36095b061d85aec13f61fc7045482d8cd20a1ed304938749c1136099b0b638776cd3d61e9919d98300ad3d7662b0601527ae15ba0c770412879249b161d9f2c2595bac9dd75fd92a919f98aadd70cb10fe28209411c61fff05869b32c83960baf05029aaccb7561fe30f919c5ac3b8a08032ab59deac12ca31f3044d827ec17b61fbb0b8d874e42af61587211a950643c1a0c0d0b78875443bc21e090fb785b443d9a08910aa687cb4102215ab0b9985dcc5b0620dcaab5c2094148a42350b8d8256c3d8e371b05415c5ae3f8a0825059785764b8d616850ad282914f9d21f6f0b188dabc3c1a171b0ec385e1c13f6089b04cd87eec2ef62894ae35c2ac4104a77ab044d8276c14760cbb0f5d822a42a3209990ef082bc410620bc504168343412ca3b2b0ac35deae104a08e30afd8761c952a0964add5c238cc95649ab21d582bf44c9563abb76582092875775ab044d85b1c138e0c0305415d6ae104a08e3065d8249c2a320a930b229745293571fc5041287d8c11c653cb3a1582a4c2d260cc30b22988ac2e361edb0fed85eec2af615870553874e4d6560a833e9585514a8321f6f1d3e9e662a95721690485592ae3f8a08250471858942bb20b2f29e59d0ac15261693066185914c456171b0f6d87f6c2b0e0aa73e9582a0cd65709c70ee38226c2d36172705fd97122fa570ab10fff827f4cc56089b0b4385c9cba2a0cf50bba8c4143ab215590aa682bc49532083112948758c3d9a0bc31f6587cb2cc570ab104128556c2bf609650fac8571470420890b115c30ec2d7609fb0f63822a48f920a82ba15c20943c4e09270a938749c2e36089b054d8266c12b60c3b0b5d827ec3d8e093b0edd875ec10f61ddb045482a0c3a7247c90ad29c1cc61e553cb84718280c15fa0a930f138749c2e36099b04ad830ec2d7609fb0eed822a467661e990ef08a0fc5dfd41cb84128270c3f0a66cab765c5a142b4a7ce92a0c87dbacd971f51067a82a1c2d0e09870b8d8226c133617bb0afd8209c12f66828b665d548c2f2a2f49059987ccc19661733045982acc2b56152b0ff58aae43ec608e30fff9392cda960a930ea987c8c2fc61d4d0f9687b34181a158705c385c6c15361f5b19109892ada970afd3b999e7641505554b8fe287d8c3ffe1d530f9185f8c3a9a15850f968ad743d9a154506068888c2fa54e4b8471827f484960a933ffc8200c7efa171b05c387d6c1536624b960887cc284971f630fff85a4cee6617e30b9382f3411361eb50aad8b46ab0971fc50fb187ffc179e1dd936d99548c16660cb32fec85ccc156608550fa5820ac2b5608f30ff59b9b455720baf26d19e6cc3e5a08d3345885f8a9b171fc5056a9db8c161a428b24c582f3cd3171dd936d95262e2fc216fd112585c1c3e0e08870b8d8226c2d361edb0ac382b1c3c4e0aa70afd8271c114e0a832e248fdf41805428b8fd09548c2f2a08550599832cc2d660a7f063f85ccc15661eb3063987f2c3e5608d50b3a859fc12fe0bff0eff857fc13fe1eff0b7f82bfc19fe1f7f047f85dfc16fe1d7f0abf9a42caa161d190bf085b843f7d550b85e79b9b419520baf0b64821fad2170ab1061d828ec2e36089b0f6d8556c11b60c9118dc8ad843e61560b8b568238c836616ed0ade821f418fa0a7d0f898224c2a2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b68a6ebc31843b4e0c670f7382f9c2c2e1d17054b9275e56d271d78bb9823cc2e660ab304858272c19660c6b3e6b5db5e8dae4073043a8343a8daf1fc504528ada4c5ae08f315659548aa5af16f5346b58b5e3f8a0aa5186f5f35eaa463a4b17d35b35e822a50993fdd9eda2a9af0c0104a0855043b2e098d3fa65a35e18021fc50fff82a34e02e6fbb05c485e243f121e25045282a94f6ae154120915ed5e18020cb1252b8790418c21da7063387b9c17ce16170e8b82a5c2f4e0c710bb9823cc2e660ab30485832cc18d658e914f69eda42c8e1547340b9f39c2e36169b0ab387d9c14f61fc7063d941ca94af7297322b9f15c3a9e0abd2aa35f15e822a62330f4d8ef6413361d473db45915e196208250b5685edc2cee0c770acb82e9c3d6e71d3063882af4c3f21f731ee49d414422a69051dec9ed0411660a19060c9051c3f8e08270613890f4155225db0b8d8226c15360bb7052d878ec15f61587062d877eced2e096520ac85da42eba775104415da5e1802625911df824843b4215a1374d82f0c1219729786589445c12ee0b77043b82adc2f6e1677063b8565c174e71d3063885dcc11e6173305598242c19660c6b04129a05c76767ce72a91826dc3b6e0be90bf487e1413860ac92c8b9eda42c8e15470b8d85a6c14f609fb0fe3831ec18f209653cd482ce2b22f7ef93bfc856dc2d520bb6a88bd905cbc2e6e170b6b91662bc2f1de722cc5b85e882e1773047985ccc1566090b0659831ac8b320c010b5687d9415ca160f0b2f85d7cf9ce681705d79072c179d64178ab291662882f51693c0bc5fbc3f3e2b68b40bc32ccaa4620eeb80bc30043f8a08250b5687504129217490fa48232419920867053385e5c10ae0c0f0f0787c3c2d1e178f062082bb4b9ce0b89045282a9456d216b70bb9823cc2e660ab30485832cc18d646e73e739548c76767ae70efb88bac2b4a44270b7b51b9e525a5546bd73c2094f9ce55231d9d877dc45d616f70fc29219af9cf55232aa05739e104a6d47056e832f4157a0cf731e385bdc2d6e43a70f2482ac43f8a082504719219c2d0a1f850522859143bee0a0537338bd2415261f2326b385c6c3db608070ac382bc41062082d3e0a5359e3f8a1f5b04fd82c9cd8ce09f724cd8276c11361d7b2a0c85fdc82cf7ce93f33c7514bccf2b5d2a915b99e3f8a15d904fb9b4d42e36095b0b5d827ec164e6c6704938749c1136099b0edd8776c61e56c67847182a4c70d61dbb05dd8226c2d3609db04d39712290cf0ab104128238c12ca4a9904fd857ec3bf6171b044d82a6c3db615870f1387aec19b6159904cc82bf43bc27e92a1d3c2ac43f8a08250aa285694174a7ca70aec827dc2b8a1dc537538789c3a4e171b04cd85aec3bb6382104cc5ba9e11c60a93057e856642d761ebb04dd85c6c1136169b0f6d82a9c2bf608a72e245f29e3f8a44270efb828143f8a1f6304718bd24d64e552306598ad74156615850ff585f8c3aa60a93057e856642d761ebb3393c5c6c11361edb046d9266ad64f1fc5249385c6c2d7615992aec82bf42fee75270ac292c62ea4f1f63047195764152617f70ea9952acce5149278f6d855ec15f61e270553950a419621fc50fb185fdcce524b193e238242c130a158505ed85f6c2e66089b04cd85dcc17d615fb0653831c42fc65c493d545109e13861f513a7e829ec2cf61e7b0b8d8226c15361edb057d8789c154e08db0afd8209c3e4e0b312e248758cf35208310f9185f12c78f1fc504129e9ec3bb255230599832cc2d6616b70b9982acc3d661e490b458592c3e960a8b0ff58292c557273472563855142b4a4da30efb87d44e9fa35ab045852b1e3f8a082504b285a14b18e0a050402877dc569a17f704e1858c4f85a75690eb15631e3f8a09a537a385c6c3eb608b1062887d44bef61df6b7a3c7f143ec6157b2a0c85fdc3a8a174504fb85f8c2d266d34b9a3c27ec3bf6171b054d87b6c19b6499ab6a3c20943c7216b72aa3dda6cef3565478bff9beec2e2e093704c78257c2abe7646a8a3c20943fb246faa0a3c209417b256f0af23c5eec2af61d390bfc5d91edef608250bff875dcb4f61e4933cc94fb4159e233b056e95e1a848f4f8705785f11e19620ab10fe287d8c11c66729258c8242c2b0a09850b9985dcc17d60c710bf1824243aa60af1054993e1e3bc20ccd2d0055e1e3f8a08250bff8e7644f8a3a4b1b228e40c5e922b792c6687d6c11b6171b044d87f6c2f76157b05ed85a1c2e4e5dfb0b37874e4140a48070b1796c1caa466a870b4285694f5f65419055787bbc2bb27ce8b543c32c43f8a08250fb185ffc12ca15453cd487bbcf60e0aaf0aec85aa4f9d267290ac282614121617330bb98222c1716154b05f58f25418e216191a1385f8c1a125198bd83d441c2d595b078fe2820942d5a17ff0599832cc2e660ab30fa5856ac3fd62ab92e03825942a8a79a90f779381c2bb20aaf2883d33ec50861f1d066185fb411461d62a703c2ac43f8a1f630fff8ad742b0a17e318ee87f3412121f2d0578855343bc25a00ae03c7f14104a17ff0b4285694f5f65419055787bbc2bb26da2a403c7f14f4f61dd90f4287e84aa462b5d0599832cc2d6609250b9982acc3d661673048585a2c2c961f4b054587fac149665faaefdc209411c609c3228a83114a2b965fb865887f142ffe166f0e9c87a149b460a050b6485514bef609e92a0c859443de21eef1aad82c628df72179060c5ebee18020ab104128238c148a1645057882a4c1222171129598f8a299f70c0105588209411c609650ee28571415260af1066187784620a171123598af22bef7507b0fe25bdee104a17ff0f6c829943b4a1fa5041c85f6414726bc30b1782abcdb661d770fe285ffce4f6233b3f2e82b742cde5523050287a142d920b3315ae8e40cc46617330ea287d6c12161eef0b8d827a415460aa912795e9eed3161fc4ad3dce7647fda4a7ba43d85ab2e4f73fed1cec92f32c4f7164704a38751c2e360a9b04cd8256c2bb61e9b219a511ee19820980bc3dc5ffc3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab11b22958dcb19a0af1046d8778411361711054882c0c3e3609db065d87aecd26a35f2a60fc2bdc3dee51ef37f75907e10020aad0fff8759416ca0b9f062f8237c2b3e17dd044688b8c14a96fef8fb187ffc161e0c8f0487857dc17ee084f0bee822347e6639150b318298c2b561e430411885a29bdf1d5504e58772c2e660ab30bb99e812b3df1fff049787f3c111a63f6a8f7c20942d8a39032a375fbbe155a52ef0b9982ccc2a961fab2a919319417961eb30ef58598ca86a5524a977c2ab413961eeb05318598c1446094304b6859ac2b6609b32a91875542aaa09e520825c3be730634953fb7583be3ffe15b5060f5fdbe18ea4b84afb7c7f14aede0a4f0b028273aaedf1fc50f02828142add7b6f8fe28c7742b0a2b5ca5b7c5ffc3b7e536f96f69951ac6df6fbb0f5f50dbe18020ab10b56828c410620b410578820542ea21ee10f1085ca43d3a089d154e833d2c2df609529aa931bafcdf0ab104128238c2b4a17a504e287b148c2a0a93057883334df314a6f84128792418ea2209177e9feec40422744b637dbeec132d4c6f841287924af31546f841287924cf32623304b287d6c2c8a0a450b8d9d852c0df1e852f339e9eaff5f08250fff822343c7246aebbd7c7ccc196609b3045982acc2b6616eb0ff5859ac9faa1522b1d7c3004156208250f24822c4152217c10bf89f402cb5f6fbb0bdf516be2d7274850b31566be104a08e305498771470d66d350edd85c6c11361f5b04ed9266aed5f2c21055855abe189e6ebd301b51abed55e62af04da9db5ad55f1fc50fff87f4c146678aeb157c2094e95e1e65124085adc995f168d17a45d2be3f8a44af0f029e2ba895f58af3c57d80dc189d58af8b5b820943ec61fff2c67930dcc25e512f0559823cc1516098b0665826ac710e15b5068787924a202168d31179e53c2dee0a433b1785f8c3aa6692f056e8238cf1361e83067e8992ad25f0a630f7585ccced9d512f86359e0dac25f0beb0ff585ccc15661eeb0635960daec5f1e430efb87d442cf20a7b0b3d85c6c11361edb046d97992c45f1fc5041282ab43ec61fff3b808318c15661eeb0539823cc1516098b0ba58332c13560bab0ff58786c2e6638870fd5825ac2b6a373b06879e53c3c9251010b7b9db3c19c60b8504d29273c1726172d04be874d42f9a0b3504b68297413521da905625273e3ec61fff0f168564c2e9a74010f0c87c6455760ae0bb67c7d8c3ffe17e30ea982f342e5a1fc504128238c59fe1f4d39a38bd24134a301f0549855142d9209650622877daf19f764504355633e104a0bc33727877dca29e0d0f0f249e53c2d1a6b4f0f219dc04156608f3066582eac3c36578eb5a7c7f14104a1f630f24944042dee1e8524479dc0415660ccb0ff5826943ea617e2bca7c7f14104a1dd90b7b87924a201514f8fff856d4ce027e4f9c8a8a824ca716e4f8fe282094a89e1dd90aec85bdc13ee1e490fc28c884b89e0a9b0f3d831e416ea0878ae27cc88415360cdb3a27c7d441161544f8b4693a3ca51e08250fff9dc04156608f3066582eac3fd61e1b1c43856d41a1e1e492bc7c32c43f8a1f630fff9bc3cf13617f7051190e3c3b267e9aa1c7c32c43f8a0aad0fff85cb42f9a0c7115a785e142cfa09a50f41875e415ba1663189f87bac13d217330f0e8e5f29d1f08250fb194a3cee020ab30ff585f8c104617f70f249bc3aa51f0a433147c7d442cf20a7b0b3d85c6c11361edb046d8cd249335448f855687d8c18461fc317d55223e17860ba3329c85ccc3dd625df0bfb9bc3e2c6217f91ffe87cc2ae1f0ab10fad8336c2e360a9b0f6d8756cd801730f8fe2824942e4a5e672e0a5f43e3f8a1fff2f0787f4c1466450f05da9e7da8a1f17ff0fff95fdc176a4eeb0b6b85f5c146e093728f1822dabc1f1fff0ada9f03a9c1f1fc5055687d8c3ffe4fd505118208c12da17e30ea685614e869620f8556918dc3ec57c0f8bff91fdcc01e79f727759c03c18c215a7050b8545c2e2e0c9731fb5c03ef3ee57f727755803e2ffe16910ed385f5c146e0937059b96fdaafef17ff341b85c5a8fef16e70fab93baab7ef79f731fb9beecd06e08b7277558fde3f8a08250f0285f7445c61e3922fb93bacf2ee1596a2fbda7dc174d79f7843385e5c9dd569f78400832c4104a797705308598412c21de70f2485a34ac6e2f4929f699e646c8a34950fad8236c2e36089b045d85eec3d767f372a3b93ddcf6e21dab05d5822cc15660c2b3b808290c9faa17672d1b9f9f412ce08e726bc8ee8a9eef0aad0fff82fac2fd61feb0b99822cc1566082b0ad5854acee020cad29bc825b43dca161d041a5d5de3ec61fff0f758c78c2bd579778400832c4104a4eeb04c8856443b2216d72d9b85a343c9253ed33cc99cdcff762f491a4a958dc6c8a1f5b046d85c6c113608bb0bdd87aec2d0e7f373c3b951de14c61eeb3c9c857aaf0ef1fc529db85ccc2a960aeb05f59edc417560ab305859dc041486653904ab968dcfcfa16570eab87764774608233e5b54ede3f8a0aad0fff8242c2b561eeb0656822b481e216630aa687b34179a17eb0521822cc3a96152b0b7599adc12da0b233e5b8589415d21778b35bc2ab4a6f20a230fce820443aae0a553fbe85b943aa20af4be5bc2ab42d5a1ead0ff68250c2a3a0b230bf68255c13d220952d1b82aa43cae7a890ffe8f8aafe6f1fab063585ccc156615ab0ff5903c2ce6f3763387889eac5e0d5b37855687ffc6fc659370611825b43dca0a5504fa822b42b560bab0b9982acc17d650353b80564de3ec61fff053187bac2bd617330559822ac17d60bab0bfa8eb8c195956378b468d9149335463785118208cbfa95a3785588209411c61f853f1982594167209c53d4487b14bd454c378ad582eac2e660ab30fd59e0de2bd658379b9d8298ad06f6fbb0f4b520dedbaa0a62b81bc7eccf2720872b01bc768ca5ad4037b8eb831c2ffaf08010fff82734162a4e231673874b417ea38d90e908788c13a14bd78e96856ac474e63d78b9982cccaa457dd78fb18778c17c6) (ReplayFast.packedGroup 6 0x15d90eec85abc125e80c1bd7d931bc508615c5212367d06104aa5410b57bad043ea2fb4126379ebec188a0845048c979f47ed659aefda0c20942b4a7a890ae18a10bd6830ab10fe2820942ade83410aa2856942b8a2843057893e1dc2818341a6379ca7cf5f61def2cf79a05cf4f60ab3042a823cc19960a2b05d587facce65a5418fe287e642a32ce410ab7a250498de729f0b429059c3bdd89418fe2820942a8a15a550a0b8506c0de59eed0a0c209482920add270f824243d8a1def3db79548cf88dce41860085ab411c617390fa8a890498de67d5312c856041462f2412d1b9ea642b8617ed054985654c129f2418b56979f43e520b390f4e829e344831fc5041285a143f0a5e7d2cf79def4fcce1deed620df43cf8be17dec620c7f14154a2b690bb9823cc2e660ab30485832cc18d6082522cc958dc3eb668172a919f39c7676171b049785fa42ade17bb056487e143ea267d5263777e063f8a08250bff85c5c126e098f04afa8e043db2166535e1820e42c5eab810edf9d91c114a2b691ba09a05b57031fc50f0287ffc111a681738eb82acc56d27cc2d1c0c7f142ffe1fff6b4087da511021dbf0519a320487aa6ddf2c2fbd2042bbe0c050b17be6042cde653f2a9f7e6063f8a1f630bffa0a043d0a1e2515b485dcc3ee608f3057985ccc11660ab30ad98286c3a360c6b060d8e40ce2724e0f20a385f8c155e1dfd2d5975a063f8a17ff0567aaa043b7e243f48409d91c2cde08a5055292d0355030b95464072a0612b63cd92c667ca0616362cfd0b8d828c41062095b0fad98ebb050308250bff828e511021dbf381fbd20487aa8c819d25afc03e903370b28a38b20c14520b1b0f8d8b3f42e36089b0518820c412b6165b3e808778494918881921f929ec8e09b0818f138e9145f519081a23f87d6c2e3617bb0f13890fcbbf5bf018fe285ffc3ffe0a2d051982235c80215df6e0085ce488fe653f0fad8336c2e360a9b052d87b6c2af608070ac38311c3ab60c87708093bac6e8e0acf2d82b24043e4a0a25060287bbc2c620a75055685ab42ffe0c912fbf8e45410221fe90ad582aa42aba08690b9985fb4155e0b8b0ff68f7e3920317ff235f8324415226935383f858bbc2030ab10fe285ab42ffe08a505528ada42ee608f305799c75c2e660ab30ad982b3c3dd60c6b060d96c1454fe0a630b3182f0cc41e1eef0b18bf00419225f7f0ff4859a42aba08690eca834441312090cfe00c7ffc145a0a74ee00c7f142ffe166f0b029317c56d208f3187f82acc18d62a7ef200c20043f8a0aad0bff82b54bbfe56453eaf99a94bdb22a7f263293ffc2cde160505318598c1286653904b685ccc3f3a16cb297f53ffe88fe653f0fad8236c2e36089b0f6d87f6c2f76157b0ac38311c3c4e1d9b217f577fe10021fc5055687ffc3f1208a515b485dcc11e60af30b9982acc2b6616cb04e585aac2b561eeb0659831ac18362a7f05318598c98ca450104b687e74a5ff0a5506608779285ff0c010fe285ffcfabe66a5153f97b6491460acf2d8290dfc180a1eef0b1897dfc3fd216691b15979fabeff0c01041285ab43ffe0a2d0f14824a4168217ed0aca905543cba090d0f62986ca86ff166305318290c17861f5104128238cb60a6a7f059c858c4bcfe1fe91bf9856e4be921ec514cf82a4abcff0c010b56859a44e36155d05a085fb42c2a15e10f105a9fe18020ab104128238c2cf20a790f1483114108a0b41054982bc414622358a23fc22c43e62155105a8828c482b9707f855885ffc3ffe0a2d0aef94afc74963f332fec8dd1c54fe7b2511718598c14c60a430fa8958dc6c8a46bf046d963341522089b0bb08e4542d0e08470ad5876ac2e6608b30ab982fac18560ceb2adc9f8e42d261d4d051a85b947e920af4a35fc7ffc145a5637066d82a6c190e0a74a95fc2ac4104a16ad047185ffca27e09b51ba38e4542b56173305f5954fc159e6701261b82f0cc41e1f512b1b8d9145e924ed50f7787d6c18ca15a50622821142e362b2b054982bc43fb615870553820b42fa67e9f0bae99fc2aa7f43d52d82594fe16362cfd0b8d828c410621f5b1234822c2a27f16ad0bff998fc159e43d50faa85d546e1616951cdc598fe104a1fff051687d44ac6e39031b2293b5411b658cd3c3d83114108a089b054899c0418b6168704238290c3fc216cd1d325c0fe3f8a17ff0fff85ce498be415f296f858bc3d0a43df056787764111a73deadefd58dcd7bf1f5b104b8336ae7bf681738eb82accf98543df8fff82234749675deb6efd0f543f6a2884baefc7f142ffe66a5153f958dc3eb6171b0bdd855ec3a727d5f0b318977c14c61eef05e1994e42c620bf92f23821a42e661545055787d2cd40152df8fe287ffc9ebe09b5043a85f3c3d0a088d2e3199a94169e2a7f1b019feec4b7e56371c8195bc4799a172f04778276498014f5f91049b57c8ebe7c5f05a751d7e2d5a36033fdd8df4c4b7e2ebf1b8585a0c48320c18beafc7bac8c8a15eab6afdd57cf8be17cebaafc7f143d0a1dd9372f5157ecf0a32ab10108591c3a8e171b04cd8256c617d415f8bff856fcf8be0bdeb72fc7ffc111a17dd3abe9548c16661f330b99822cc3dd6261b0b318977cef5e0a62be2fce40c6c8a58cd30785317e3ffe15b537cf5517e3ffe088d1ba38a9fc833d585f8bff929bc159e1eef21ea858c46e160c19167e8976adf3f28891ba38fccc54fe16633f278298af73f16ad047185ffc3f0608430621823b42b7e1ecf0af7858c4de1e2ecd1c818d9142cd21f5b2c6685c6c4fa6719f84038561c3b2a1e0ca0cfcfccc4bbd7e9f8558829c4106209110ec487f6c2e36085b04ad87d6c2e226e1f0b985ca7e180216ad0471858c473b2390317a48d914ac6e58cd2637951bc3eb608db0b8d8226c2f76157b1c018316c3a720bf920ac87d743d460b410bf682a4c2ea21e15358fc254c6c854b1fb877831d44042164704a38751cc4f6171b054d8266c2b36085b04ad87d6c18760a0705438576c3d360a9121b785cc43aa26e1f8ba887f829c3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7d053e8545c146e0a8f0a8f8297c107e08bf055f87db42c2667ad7dd08277d78a20a3368286f1463f8a08250f5f9beec3a6608a505528ada42ee608f30b9982acc12160cb306358a7b4ac6e342d0fad9f39cd02e171b0537828bc2f765072e828c7ffc111a1fc50fff82e54176a849157c88333cfa1eef9185529275b5f23c1910b998272c2b561eeb060082ac43ffe0a2d2b1b87d6c11b6171b044d8201c2b0e0c47062d87aec2d0e391515b4823cc15e60ab30ad9832cc18d60c1b153f8298c2cc630ff05e18290cc41e0a6f0b7787d44a80a163158c8824343d9a0c2d0e96829c41312154d0b8882bd410421fe0d8c8c20041a2a1d95052a8248441c5c191865887f143ffe0b330ab985dcc3f560beb15b48a9fc618e3f333d9288b8c14c61dab0bd58598c116615b32b1b994e4c41e1ef30615833ac15961f5b046d829bc2dde171b044d856ec3d7661d92a02832bc145e09d92adc9f8e4170a1d4d04d287d1418e275990f7888953092308010fe282ab43ffe1f250452828942a4a1e050b028301464c65fd91f998333c14de16ef153f911fcf64a1f5b046d85c6c113615bb0f5d8e454ac8a61d92a02856ac3b560caf051785ccc116615730445825ac17d61e8b0615833ac2c365bb90ea69340444f217a304b685c542bfa0a55052e8279416420980c688c32c43f8a08250fb185ffc3ffec811068282c142e0a1f05057385d5c3fee0bef048f85c7c113e1e391240bee84d9ae0c1f0f4f82ed41466088d05588209411c656371c818d9143eb608db066d85c6c11360a9b052d878ec117617bb057d8561c2f8e0aa7062d82f6c3d76168704238331c2b8ea1214d5097dbc3c9e09af0bee9fbbc3ade729f6310827143d8a15a50b628773c15260af1230a9d804d02e0ccd0559878241316176122d97204619621fc5041287d8c2ffe1fff76f08578c112e1d3704df878e44902fba1366b8777c177e0bb5051982234ac6e39031b2287d6c11b60cdb0b8d8226c15360a5b0f1d82bec2b0e17c7062d8331c2b8ea121394287bac2bd61733055985dcc17562b691abd7b78610020cb10fe2820943ec617ff0fffa5b843f1a084d06268305c17ae0b0f05cf87f7c2c7e27410f1c9b35df7420b3f056f828cc111a0bb50e96856ac3b561733045982ccc12561fab06158aa4c9b6609816b70c5484ab6596e18fe282094155a1f630bff87ffd72c20c6d0536876f4177a17bd048b830dc3e7e0bad0f71878e44902fba1366b87b7c2d7e0bb505198223410020c010fe287ffcac6e39031b2287d6c11b60cdb0b8d8226c15360a5b0fed878ec117617bb057d8561c2f8e0aa7062d82f6c3d76168704238331c2b8ea1214d508233cbede0c6f0beeaf5846ef6552326f782794130209210f8a8c49c168215550eec857642ea209cb0ee5830bc115e1733055982784f5f6177305d58cc8c1959bd618fe282a94fbae17730fb9823cc2e6608b305598242c3dd616eb06598298caa46295b05916e58610020cb10fe2820943ffedf810f1c929bc49026cd759e0828cdf742c7a10446958dc720636450fad8236c19b6171b044d82a6c14b61fdb0f1d822ec2f760afb0ac385f1c154e0c5b05ed87aec2d0e084706638571d42429aa12fb7874e538c2caa10b4087a441322159145d06718610020cb1055887f14104a0c810530859843cc21fe70b3385d9c2fba7d0f059282a95ff421eeb04f585ccc11660b8b0f45916cc12cec62104738a08501821d66ffd0c298c2cc625df05e1994e411ce6f0f0b999ca7c1552090b3f37827a42d920966e3d0c7e9c172ecaa0fdd0c300410ea0a9179409af7c2bc250330f9862e863f8a7c5f2b1b8e40c6c8a15d70fad8236c19b6171b044d82a6c14b61e3b045d85eec15f615870be382a9c18b60bdb0f5d85a1c108e0cc70ae3a848418ae1e050bee9f43c3c4a0b254d508255d6d421d57394f9f9bc2cae16c9055c8592c3c9617330459827ac14c665390b316da864bbe1eeb04f585ccc1166154b0fd582fac2c364e0f047c66a86104a16ad5e108238b95431fc5047187ffcf8be56371c818d9143eb608db066d85c6c11360a9b052d878ec117617bb0abd82bec2b0e17c705538316c3d76168704238331c2b8e088d5090a82843c0a0c052fb78593c3ea2f8212d1b8a254d709a0a1840082ab43ffeb7210eb282d94120217010aa78567c3b6a2b5965e06dc87ea42f3213af182d3c749639151ba38fccc2b562a7f43108298c2cc61733329c8293be64308010fe282ab43ffe15490ea4823dc121e17dd0eda9f57ce9f2862104f4877642bb24c1efa90c20043f8a0aad05528ada42ee608f30b9982acc12161eeb0635ac4842a921d49047b85f7413d1b121953f9c75d0c4230ff052768486180208e312df99164799a4147050c83064acb24c6f20ac970142ed217510b10854a4d63eebc0e310df9bce53d8621841285ab411c61f517c1087e14b46e4c6f05218770c2b86fb4133ea8218c2fda0a93312c82f0d8841bc218fa8be0843f0a5a3726378770c2b86fb4133ea85fb4152662590b51b108617a60a3128fc7e0862d5a08e33f3e824641672bbc10549a3f042fda87c10aae82574b35edfc12637985bc10f20a31312c77f06156208250ad2821144d863478c7e0c20942d5a1fff05168770c2cf20a7904ce8bb0b0f8316ad75e085fb37783082506228570c14f1ebc184718e4741525cbc18fff82b54176a641ed9e0fb704116e1fc528b4a070411be084f56e0832942d4a1ea539877b706f8ae1e96d6e0c7f1411c681c10fb4b8b04114a0a0504029beec2ade1def223f858c43eb608db0b8d8226c6c8a1f512f3e822ec2f76157b0f5d8cc54d70a5a36c0e0c5ab411c67c5f2b1b8e40ca2d21f5b046d8273c2e36089b1956896fcc8b23ccd20a38296c3c760afb0ac385f1c18b60cc7050c83064acb24c6f2e0290564e2b1e2c1855887f14104a1fff0fb4a3104df76ac413e2f958dc720636450bef87d6c11b60cdb05da85c6c11360a9b052d87f6c117617bb0ac382b1c17b60a3b0f5d8571d3e82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc8915b4b2d455913df0905777322664c63f33153f85a342cc6b471052182bbc833e086f0fa89d13c482a08f4cc44c7f14104a84f104daa7c2419ae1fb76338a8c243c9208a515b48253d96a2bf0985b7b7c262d1ab470cf84c300415620825418487925d8620b910bc882e043a621f5b046d82b6c2e36089b0b4d8591c3ff6173b51848295c4b7e0a19718485a3452f9e309957385ab346131fc50f02a0b4306131d974868bb424799682d10f5b7b4263f8a1f697e048c98c7e6669b9153fbe4243b6e1605053193f542cc5f9098fe2820956c120c0505dbb04244b7e1647307c85c6c18521f854104854ec3fd1c109d0e8854ec3a76171b044d82c6c3db6167b38ea8cfcd69e260f8db04c20948b720a630b31826dcc41e0c290fc282edd04121fe90a9d874ec2e36089b0f6d8591c3c4e167b19f9896fc4902b4f0c104c21a45681fc098400830043f8a0b890f1282c94114a0aa515b485dcc3ee608f365a885ccc11660ab305db85a2c13961eeb0f0585e2c19660c6b153f8298c2cc630ff05e18290c3b6e95f112df85c0c160616470f238251c3a8e171b044d82a6c1336159b04ad829ec164e179b041d875ec180e15db0a9387a6d3de20b115ef882d042e820ad10f14826043c4217210b72829537be30ab104128238c2cd215310b0887fe415e209c53dec82a4b2be3a1d10a9d874ec1676171b044d82a6c16360b9b0f6d87f6c100e1e270ecd859ec3ab615c738eaad3c4136e9ef15578856dc10d240f8cf78c30042e2296f105a0859a42a620ba10acaac6432de30ab104128238c15a21e290f70879e415e20c4504989385355e308010600820441622bcf1049085c8416820a550568878a42dca1e20de78c200413024785046087d042cb2089904fe8f3a369e30825061487e14ab46270b057e8c62b09e31fff7238b19c512e2c9710ecb87adc176a90d11c8a95914fabe326334dc856ac54fe17336db8896fc3f8a83710b02830143b6e0bb750e8854ec1676171b054d82c6c3c4e15c738ea8df04c1f1db718b238251c3a8e171b054d8266c12b615db0f4d8cfcc19220a91349a983e306e3082505318598cdd724fd53107826dc3b6e0bb7061487e15e9a225bf0b238251c2e360a9b04ad854ec2bb61fe919f99dabc5681c9718b46bc5c312e31f693e877c5c618020ab10b56bb0c417221791042882e042ce20a571f3f87d6c11b60cdb0b8d8226c15361ffb12bc8571c122a0a9d18df719c615621fc504128238c3ffe088505428335c3f6e0bb527758792464c63f3304a78a9fc2d1ab47105b783014a8be16630ad78290c3ea2744f1ad5829e368e3418d13ce896fc7999e471855887f1411c61fff05c487894164a08a505528ada42ee61f73047985ccc11660ab30b4587bac3c16178b0659831ad97620c8505428335c3f6e0bb54168b2d4454fe094f05b78c3fc14c616310ad782f0c17f253050b4689e744b7dcbb18400820943ffe0bb54868a0b4596a22a7f59588c3fc2cc60a430b468765c3d6e0bb70edba4cc44b7e0a3d059e8591c128e1d470b8d82a6c1336085b04ad854ec14f608c70f638576c2a4e1e9b064882a44490208110bb09a4d4136ea6b10ba082b443c5209810f3c87fa416420c4504348e3acfafa15b6d358c300416821fe1049087844516647850adb82b242cb2089904fe92cd365630c01055887ffc176a82d165a88a9fc61fe0a630b3182f0c1486d8b1761885e443f22085104208295ca3660b570fad9bc3c2e361e6938cf762c6180208250fff828b43b2e1eb705db876dd266225bf059e8591c128e1d470b8d82a6c1336085b04ad829ec2ff60a870fc38576c3d360c9105489a4d5966208210568878a43dc20af50f3c831142d99cb31855887f84122a0a090bf882bd32663a1d11b2d854ec1676171b054d82c6c3c4e1d5b0ae39c75419220a910f4185a0c6f822661040885d842cfa09fd04db856dc11326d250b2c7a4c618020ab10fe2820943ffe15610eb096eb4176a17a70f2485c443ab60a9b066d85a34e89e418d0fb38339c2c0acb5115b49517b2c63ec310abb798c692ca1d511a5c718c7d8621d76c318c209554621e65122d8e96c40fa2378d518cccb4728a0a07048385c6c2d360b1b056d960cb44631f5b056d85c6c2d361647048388084bc69ec318b568238d1062087d063e829f43eda161333d685a34104a1e496540b414370631fb3043985ccc1566177315b49c41310631fc50fffb6344114a15250f0283014176a088d19319af0d3fa1dfd1de6882ab33fa3ebd15de8a45435fa31f517be8896fd7ba1f7d185588209411c6164704a3a9b442e360a9b0ae1898cb77a308250f2485a34f73debd1ca689c4145fc60ab30ed585cac155608b30b0da8f462cea0aad1099b734459cdbdd1860082ac4104a28336aa88f3342a761d3b059d85c6c11360a9b058d87b6c2f761e270b3d877ece3aa33490fa8874c43fa20c31057882d04108a1e292bea6874618020c19050ca7b442cd21e29140067b46c78616acf768c5dcc11e61733055987bac18d62a7f0531940d42cc5a6d1860082ac42c8e09470ea385c6c1536099b0fad829ec2bb61e9b0e9887f4418620af105a0878a4516582d18fe2bbe449dd5bcd18611b734612da1f630fe1940d42fc61e7d218d7d346b6020a1938ea9da8b29a30beb060d85ccc2b6615ab05798ada45fc5d8d18b568238c2dea288948a885e0c10860c4305b6a834321a31fff05daa954341a308250fff90eb43c920b9505daa9545baa21f690b468e40cc4667b9f046d8226c3ff6168765a88ada4a8be096f3147878a43ea20915067a72d462ee608f3057985ccc156615b30f75831ac18362a7f0b319883c14c5dd518fe287ffc3d9e5e0f0bd087e842f121f891a60755462d5a3be93ee1828634aa3b95115b49ec9464c62a7edca8c2ab42ee608f30b9982acc13960cb306358fd8c54fe50f8c8a8c5a35c2a336031abe8bbf4de3208250f2499e64a7daca815840a34439ca326830ba893d93eca31fc50b568238c2ffe1fff4688856f410fa) (ReplayFast.packedGroup 6 0x158f0fc78a22444d256aef2f4c5ffdb3d2a9e90f8f8a22573d36fbb04cf767a62ffe1f1714449b1bb53d317ff6f74826fc2b7e09370a9b85c7c2abe163f0f1f822fc3aeea2e9536477ba63ffe088d6b747bba62cee0ab705d38565c2f6e0b77436475ba63ffed6c94c74a33a4afee65af31b7a5b24df7608b70fbb8237c19be0cb70b9f85c35a5d3dac94e6464ba64e46dba8f174c9c8da9d1a2e98bff826fc2e2e1f170a9b8263c2b1e171f0f8f8257d14918ce98bffae2a3e9d308010e9082743a9d31fc552748781511d1a4e98bffa63a5b7521e0f04afb63a6df7608decc74c5ffc1292098f37dd8213b11d31fc5041285ffc2c0a0c054bb4b6ea412920c670fcb8203c2c1e170f05478263c171e0ab7047b857dda6d20bf6cbb4c20942ffe156505f387b5c3c1e1fef0bcf8297c12be0b5f043b8553c2ede1daf69b4c58e467d2afd0f1b4c2004155a17ff05d582acc16161dcb0af59d28db75209490aa48752416921fa7063387e5c101e160f0b8782a3c131e1d8f05c78780416021fad58b4a4544156db16997f1a534570625f130ad582acc2e66097305b98252c1696172b0555824ac3ed6f6698fe2820942cea0ab77534878142c0a0c05047b857dc17ee9a698b1cad8a3d4d308251134ba1a411ee08610f24a09a42beeb62916738588c17ed82698fe2aa1a568d21d250f429979415ee22092d9a82b746e25b469865887d8c3ffe0ab90b5c859443c8616b10bf1827442b9a3fe2f434c5f7520d1a8698fe287d8c2c460c630fbc8790cda659069865887f142ffe1fff0531827a43f8616230aec82ff4139a0b1505fa8df643d69b7a98fad82b6c2e36169b0b2385cedaaa187a9841287924e89e4b1eedd4c200419629da90f80831843f6215a7043385b9c3bce0a170a8b8225c192e57f76414a4544174d9da98fe2a92a43ed2bca97e54878142fbaa9a9048287b9c2eae08d70bf78587c2a3e089f064fa47255391a9a9840087f14155a1f630fffa8aa42b060b830e9b856b42f5a3a0b131587bac13d615eb0ef585ccc11660ab30f5982ccc3ce60c0b0f2582eac179655230656875542aaa0b4d04f2826042ca20ca111f3877a43a4a1dd91a3d68aa6f81e0bd764e4885ebf953b4a976546f2a6181e1f0f0bc79e7dbd95317ff04df824dc2e3e163f38076d2a7ad9296c937dd87a7d12e1a4a98bffb34a5d152f0a95c54c303c2e3e6fbb0f4f7a2a6180217ff0b209b1bc3e2df0a9841285ffd999217ff40548557d81536fbb066f602a62ffed72904df856fc2a6e1f1f0b1f878fc117ef7298edfbbb243aedd729eb649beed2d9208b7596497f6529a25f1317f18d78c156615ab0ed585cac15561733045985dcc12560c2b27cd8200419620aad0fb187ffc139a0b155764734a610020cb1041285ffc3b46ca290b48826443b220bb10bd88769c2f2e1f570b6b85f5c146e09370e9b82cdc18ae16396094a45442b2dc1298fe28d78ceaee37e3153f8565df452160506028255c3aaeb6298412abf457ba21e6505d2821944ec625befd14c7ffcb26e16635c14940d4463a08ace514f48a4181e1f0f0bc7a1923a45317ff4e14826fc3e2e15370b8f87c7c2abe163f7924670a62dea8fc8f614c2ab44ac6096d1fb182f2c3d661deb0b318298c1286162304d7abf443addb82985568308c13ea096d0f728295390530aad0fff82734162a08ad0ad582eac2e660ab30e95822ac3f561dcb153f829543dca1675381a63f27f7920983054b85cdc153e175f0a9f82afd22a20b76fde4c5ab411c6d3c90f7687c4c11260b170f1b8547c107e9630e9e4c30042d5a6bc346e4b57243eca0ae50bf38275c2fde081f0fcf8217d0f118dc98b4b8327c127ed248eae4ee7250c92178d0b0b87f5c3c3e91510b3b6e726120a1ee7046b8587d539391510bdb727262b561733059987eacaa462a92c8e4c7ffc139a08ad0ad598f5cfee1fec98fff82734162a16752d897bb263b1a4b6ed764c59d43bea0bf50e909bc4c1301d6c9b7dd82cfb2d936fbb05df79b26df7616bed364c76fc131a536ec364c7f143ffe0a33432476b263f8a1fff70a882c3512e20bb50452a0b4365930ab1041285ffd39920b710bb8878dc2a6e0cb70e999535b399308250bffa132599930a0f044787a3c2b1e1f8f06279baf419ee1639301b613262ffed0c90adf87c5c3e3e155f0f1f822fc3b7e1d7704c6b8543a193a94977a49beeccb5e6c6f0f5f8337c133ef548efa4df36473b225bef7a4c2ac4104a08e305c49af0d9692088506428279c103e0b1f0b4f8267c3f6e094f0e9982af4131a70a2e5a4c2095c6921e5f0faf8337c3a6668d6f1a4c5ab55a9216ed058b855dc3d7e098d1abe94fb578a1ad49daa485efc132ef549c8a887ddb6a9308250e99a95243d9e68d6d2a4c5ab411c60abd301b85e0c3f061697213a85ddb52930ab104128238c2c9a1e4d06498785c10be0a3f0e9f825c43ae20a130f0985cfc3cee1f4f37dd82af43a66098d0b1c82e24a1fa73b3301971926df76173ec324c768c5112ba498bffba4c5a49215370ac787c7d1493155f7924c78fc2ffec630e924c20942d5a08e30f1cbb1243dda09ed0f898224c3c6e9630f624c30043f8a16ad74c487d9411ca0ae504eb8207c10be1f5f43c48229456d20c770bb9823cc15e617330559856cc3dd60c6b060db81262d1a2a7f05318598dcb120bc3310782a1c3ede171b0b188561c3c19f78985f585dd42e66154d1b0579e263f8a08254ec48238b0f131fc504128238c3ffe0bb519318fccc18ee2a7f0f2485a34995e349539a3b6624722a15ab0b9982fadcb129d898b0283014175e1f6f0fa8833d43eea354d0ae18cb2bcb130a630b3193f5414860baf0fa8833d3b3130a87339385a1bd3130b950600820942d5a1fff734485d243e92085705078223c176aa309067b85adc3c921fe90a9d85cec2e36169b0f6d82b6c2d1a499af344c238db5120b130b8987cddd8621776ed44c2ac43f8a0825047187ffd31120a4d0f26820dc176aa3090fa7879dc3c92dc890602ab223b913))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff04e69c415706208ad0559856ac12e60b7305858252c16960aab0b99824ac3ed60beb7b34696e75e72b539060087f14104a16ad795c87d9411ca0ae50fafa6ae42c0a0c05063b82ebc3ede1e490fa8b7ae3fd73c599153fbece3bd7308e3265785a34692a418d6cc49cd1dcf121f5b2b879c2542e366a2d05499ffe4154e1ea315d966ae6104a0c770f248e92d3bb18ab9d05c87ffbe5731fff6e5cb0ae525d20bdf515cc76d5a5b1c2b9fe5cbd0630573c0b905317f2e6104a84190bbb772e63ffe9f39056aac2e52671ccb98b7ead2e43c0675e4da5cc5f845a9616ad0b7eae2e415060c150b2e88bcb717317e105488256c2ab6171b044d82c1c3e0ea818d85cc7f143ffe1ecf0f02a82e63b6a90d8e05cc7bac2e661d2b04558eaebbe73a23143d467ce74e7275e305a76bce6136a08756dd4aef6417be1d9f696c9718c169da7398fffb1ce615aa0bb56dd47ece61002eb39058a874851871eb398fff876d4f14609cd058a9c4142ceab438c99cc76d5c271e339860082ac42ffe16410f20855843ac21f71047882c5c3e2e1697771c8799b6a730c010b5685ffc2e921f490464833243d1e158f0fc7bef642d6ea9398b46b98c43fd18939841285a343c92b470e89cc7f143c0a73def09cc30041562f6390ab087584162e5bad571cbb8e6727e5aa2d71cc7f143cce1e05486c7d8e7cc721e3733d6bd0e42aede639860082ac43f8a0825421c878142c0a0c054a1caf0e417221791052b8555c16ae1639173f87d6d6f52171b0b23896fb78736bc37a1c770e610021fff04e682c55be328c39a23d82953e873841904126d0e615660aab05fa650e6104a1d971659858e50f318439860082ac56fb20b910bc88214410821d97041285ab43c72dbd9056eb706414c60bc30b4685cc43eb6171b04038561c2c8e1e0d1010825743b29b7d98412878e5a5b25ed904129228d08321eb6fdecd1abc19edbbd9edd48343bb7b30c010b56b97642aca1f65047282b942fce16d704eb8583c103e1f9f042f831dc104a1e494eecd9a94fabe2a7f0b318290c3ffe168d7024b6625ef11e5d9860082ac513b215610eb087dc411e28b59043a91a04727e3a3ac4ecc30041562e6d905c885e4416e217710fcb87b5c3b2e9ed96f6cf6ea43bad9ed9843a8f9fc3eb60cdb0b8d82a6c2c8e1e270ae38850bcdb39ad90fab8203c3fde1e1f486cb6b6726b2094ecd6ce4b642f1a17d70b8785e7da5b290d90fa774b663ed28798c96ce6365f9b282d90fb4afd6305b388d90aa77f36610020aad6c6cae3642a921d4905a482e5c3c020b010fd682add3eb2090f3eaf9d3e562d29150dc6ce7d65e1b1d8d98fb4b836331b30b0f05cfa7d65b7520adec46ce7d64c83df0d9ffacb6ea4169e90d9cb0c9228bc1b308015a4c82a051eb2ff59edd48575b7eb30ad705cfa1e633eb3d41904127bd662cfa16fd108d8259b1eb317ff0b4887d5c2fae0a37049b82cdde831c7598fff827acec0a15eaddacc20041102cb58cdacc21dc14ee0977777472d67b7521fe6c5acc319c17ce1d1772ac8205b26b30ab10fe28238c3ffe8799044283214150a080f0ff78747c153e09135cf4828cd4ab20a1f72acca225b751a5598fff82234104a0875752c82c6c3e361e9b0b8d8226c13361f5b0a9d87b1c2d8e1d4712dfb99643f6e245b060c87994549616ad0ad7b596416de08690f34ae963acb3cb516e0ca4863ccb31fc50b02830142b5ea1d105b76e9662fda0c030fbe8320bd4b31fb7482c820943c922733512c99a94fabe2a7f622c6896618021fc50b02830142b5e0b6f2d8294c1416760a9b0ead83244152215e105a087a842d4215f8e22cc2ab42cc60a630521b416412da09430ad796c143ea21d3b1022829e3a0b30a235f84641661802082512df82cf42c8e171b04ad87d6c1876153b0f2483244152217e10af082d043d4216a10ff48acb43a618799855887f1411c61fff5a4c82934129a170f0bcf830fc2a7e1d716324828cc5112959912dfbe6642c8e1d470b8d8266c12b61f5b0b8387a6c3cee0875754c656663ceef999043aae6638b3366a5153fbc863f333a4a90b6f6e666104a16ad6b4c82c6c3e361e9b122d85c6c1136099b0f328256c2a7617070b2d8751c14320c19474c85fb4cb8a0a69141263a662d5a1f7d04ce858d3ad33e2990e9d82cec2e76089b054d85a6c3e0e1d5b056dbaa66180208250f249f04c19220b410b5085a343e61e299841282864183266a53eaf8a9fc3c9227332d828976c10de0aef760c8977b693308010556a82643aca0b65062f8757c120217016c74a62663f8a1fff0519822356132f4190acf6c26615aa25690b99b24649609a099cf8c82c35be928a190ed19d763be33d6e1040067c663f8a0aad0fb187ffde83287190f368278d2d921ddf0ed1828cd945187198fe2820943ffec119788c87925c6320a3337dd85f7cf14656457f64a4543c633f6190fe2ae465b75266a52b229f57c54feb5190b02830142f5eafd104776d466155a16630531a4544162a3beb052a82474891db9198400878041602090f1c8ab2466e06e086171b47c4663f8a1fff450c828cc156edba9053b704663f8a0aad0fb187ffc177a17bd7364828cd2fd294190f6f7d86731d26fbb6b9485f7b2c330b330659826cc2e660ab30ad9856ac3dd61feb0b358a9fd7831ca19a902933c314336fbb0fbb7c866cd4a5ed92b2293193243325df14df8a9fc77460c6b055991b63783348370b31770663dd635570af57b0663f8a1605060287abb183316397a0cc2094a40ad419a422933c3283308250f1c821d412ee8419b5ef87924ac6db8198b45823ac3dd62b2714f56a0662dfa17e11a65620663f8a08250b568238c3bb215d90617822bcd14616fd0bf0882fc3ffa08031179822742f3216451db76dfa6888a45d522af65fa63ffeebe93eeb825dc3ee608b30a95856d4ea469150f5f4c7ffd87d20b0d0f86b854412edb3e98b5e8bbf473b286311b01b394387d3097748a887ffc176a41f8eef4c5ffdc5d2e5e905078223c3d1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca25fafcbf513144bd025053b7c896d786fd44d912c7f1411c617ff0fffb961414660d13058985c4c2d2e1f370adf889a54cf1cc258fe2820943ffee58505198a2243c72f578d212c20943ffee5850446ba0942c727faf067b7a0963f8a1fff72c2828cd4cf1f0258412878e5a04b1fc50fffb96143b460a330446821d5abf1bfc58fe287ffdcb0a0a330446a2ae39f8b0c01055887f14104a0b89045282a9456d21773047982bcc2e660ab30ad98202c121609cb0659831ac1836f9c504a082e442f221e370f9b8765c3c7292850fe287ffdcb0a0a334c628295c3a621f5b0b8d8591c4b7e9ed943248775bf38b16ad676285bb413dac9c50abb6a717318ac1c4e4e2c7f143ffee5850519a6314111aeed10b46b0716e68e4caf65409bc645dfa53ed1b0189f15eca1cec58b56a6315358a1ded0bbb90eb59f721fc50fffb9614146698c5441882f7b358b928572c2a6314d78692c50f5b85adde8329b58c962c30042d5abcc50ba487d2552720cf6de62f5315cb0a28890fe287ffdcb0a0a334c62bb0c5b189d4c58fffb961415aa088d0fe287ffdcb0a0a336c62c76d4bbfd98c5860087f142d5a17ff0fffb9614146615650fb28239415ca0bed0ef385b5c2c1e17ef0fcf8597c3cbe155f0baf87d7d168a08a53c0b831dc2ee608f3057985ccc156615b30f75831ac1836088d702462d16104a1e390fe287ffdcb0a1da30519822358e72f6f8fea2c7f143ffee5850519bdde3da8b1fc5041287ffdcb0a0a330f1cbdde3aa8b08010658820942ffe16910ac8876c43b4e17970fab85b5c2fae0a37049b82cdc3d62e245062b878e5cb0a84454622a25c42bae17dd1d258565c104a08750f249af7c44124cf10b4687f143ffee5850ed1828cd6972418d3a278595c3aae09570b6487a144bbe45af0f21b1d63c48b08250fffb96142c72088d0fe287ffdcb0a0a336c6cbd065c8898c458acb8563567d2df390bda93c53c88b27230aeb691163f9e1dd929cc611165112e584fc22c7f14104a08e30bc68324c142e1e170beb820dc2e1e088f0b0f85e7c10be0c3f051f854fc3a7eb385045282a9456d21e770bb9823cc3c72173305598242c13960cb3063587f143ffee585051982234f9aecb510fa7a24e415ddb3858412878e43f8a1fff72c28768c1466088d66c2b4b64136a0bb56afc85b7b9b0b1fc50fffb961414661f4f0f02a2ae3cb0b17ff78c2831842b4e08670b738285c2a2e1717064b82e9cbc2e1e96f8c2c5ffd050a09bf0adf87c5c126e153704c78563c2e3e1f1f04af8557c2c7e1e3f0f9f822fc3b7e1d770ec6bbb243f8a08a505528ada42ee608f30b9982acc1016090b04e5832cc18d6c2854942c7ffcf9ae152d75fc70a16525a3fecc142c20956a0a1e9f0bdf85cfc167e0bbf045b85afc3d7e08df04cf8337c196e0c4f04cb8213c3eeee8850f32932bc4901e8858412b1c14139e163947dc87f143ffe17890f528ada42ee61f730479b28642e6608b3055985f7ca7aa09cb0ad5875cc1956172b6974859d537f1c7058fe2820943ffe1e390f24bb4142f121f89045282a9456d295f90bb9823cc2a5a173305598202c121609cb0659831add7f1ed05e7dc87ffc2fbeb4a90b86b6b236a0b08250e99a7015f20a0a0f0f4787e3dc7f1f9058fe285ab411c66fbb045282a95fc0ad2050af685e0c3f0617130b4b87cdc2eee1d8d39ee7f8162d5a1eed0ade828dc3c6e0a8f0a8f8297c107e0abf0abb8be7c56d209b50bb9823cc2e660ab304058242c13960cb30635bafe4199e0abd119d74816156208250471b8fe4110a0c85066b8207cfbfa1fb6ce02c7f14104a1fff0bc68785c2fae08370b878223c2c3e179f042f830fc147e153f0e9fb19243cee3a4b0bc487a94114a0aa515b485dcc3ee608f30f1c85ccc11660ab304058242c139615ab0eb9832ac1966172b0635859d5d7f21f4f055e9f21410ea16df6864a6fe62e1a7fd6f5fcc2004155a5523340b8ececf9ce0be935f285fa3c7f32269301b68fe7e83260eee1fcc7ffde8325db2fefcce92c97ae1ffeeefcc319c17ce0a97040b821d5bdf18df9856ab77a3ebf31fff0edaa47e3abf30ad54b7c657e6806e0cb0f2fcc2ab42d5a1eeb04f585ccc1166092b0fd587a2ddeb20a8304fe859745cc242f11179647e62ffe09e7066b8283c103e0b1f6d6c87c7bbdf30c010f2082c5d99f20816e77cc209518321666fb7cc207c3b3e08754b7cc200575f21e81063387e5c2e1eb7b8dd7cc2004155a9cf90ab28759416ca0be70f6ba0be43ffe1db52b228295415ba9ad8c17cc7f143c0a154f1d25a1e6339f3ccf90bf38217deef1ccf98fe2a63e43c0a84f9627c8785c106e3a4b49ac713e67496e138c27cc799c14ae3ccb0fa7af0e331f30ab10471b3de4149a094d0f0b820dc3f8a082557bc87d3c3cee1e494fbc820bc3bb2d138cfbcc5f84471655e4d7bce8ae43ffdcf79c55cb8ce5eaf1f7798fe285ffdeaf208d70ffb8303c2fde151f0b8f8327d19d21da356bcbb5e415aaf4194facadfa43c9e1e051d2587f14104a28cb0eec8773c2f6e1e49665c7b5e725d20c1ed6bcc26d410eadba9060f7d5e62d5a17ff48bc85bb43dda09ed0a8b82a3c117e636f0ed1a25e4136a08756dd48277b12f3b1795d248277b62f31fff056aa4ce322f30c010bffa99e4128215410ad387e5c2a6e1f374b3cb59e43b46b6791d25b98e36cf392e90eeb759e6df760cb6cb3cc26d410eaded8d33cc20042ffe927904408219c3bce1717453c826d410eabb58c53cec9e525d21fe6d93cc209508320ba6c93cc5ffd28f215bf04c78563c2abed4796e3ceb1e42ffe91510ebb6b1e63ffe1db5335295914bdb2feb8ea3cc5ffdee5194798b56adee531d2b8794c3c82fb58151b8798b56877b4cb5d9879ab579beed1f7209cf041287ffc172a89710bef821d53eb21f770f24888256972092f3d3d9548c3b6a5ed8e7dcc21d4b7bd8fb9e96cbd064a7a9b7b9840082ab43b46a5b904a4855243a920b490b0782e3c3c020b010fd687ffc3b6a7d5f3c5182add22a2) (ReplayFast.packedGroup 6 0x3ffee5850446820043f8a0825055685ffdcb0a98c55eaa87a04129215490ea487e9c18ce0b970fcb87fdc101e0b0f0b878323c151e098f0ec782e3c1602b0d504528781411ee16391d25a7c6361ab082572c2bdd5411ee17dd77aa878e43f8a1fff72c2828cd6f71ef558fe282a9456d23ac304f47dd563f8a08250fffb9614146616395bdc87f143ffee5854c6285e2456d20ab70fb9823cc11660ab348a8875cc1956172b04e682c542cea3608deaac2004104a0aad0bffb9615318aca550eb282d942bce0be7056b87b5c3c1e0bef0ff782e7c2f3e0c5f052f8257c3abe0b5f048085c05fcaa154f0b1c8e92d313233591eaf7f9563f8a1fff72c2878142fba1db50fe287ffdcb0a0a33052a8272c3b960bcb0b9982acc3d66177305f582eac3bd62b695e0c7295619621fc5041287d8c2ffe1fff72c2828cd122a08710482834142e0a1f05057387b9c2eae08d706078587c123e151f0b8f8227c193e09b10ad885b8c172ade950fb4878142fba17b70f24878e5fa8a0aa51d25ae655772a55230599826cc2e6615b304e587bac2cd60a6373ca87b9414aa0b15459279e56155ae5854c62825b418469150ddcac20043f8a1fff72c2828cc68ceed9571ca82fa4669e3e27109378e563f8a1fff72c2828cc3e16262b0ad985f2c4be5ed958fe282ab43ffee58505198fd8c179617cb0f59856cc3bd61f0b199d8598b732b98c5060f821d444124cf159928773cd02e0ab305398262c2ed6fe95057087e8474f5fe95855685ffcf945de9584128793c2c7217b70fe287ffdcb0a0a334c62bf514171208a50552bd06547f20c1f4e4a82734162af515764a85ccc15ba1673040585a2c2c9609cb0ad5823ac3dd61555798a874b3392b98c548a87b25610021fc50fffb9614146698c504e682c55ea2a17330b398202c2d16164b04e5856ac11d61eeb0e96a5c542aaa1655153f85b5413ca1dd50aea821ac2cd61f190459856cc3b9e152b04d99568c156a09810608854bb2e2be585798a8a9fc10d60a6b045987acc3ae60cab0f95859d417eac9150efa7cc5610021fc5055687ffdcb0a0a33052a8598c123a0cc10eea857543e8616510f8c85f241571f5158fe287ffdcb0a0a334c62855cc3a5608ab0fd5859d454fe0bf50efabb0a5922b16237a74624563f8a17ff72c2b2854137e15bf0b8b87c5c126e15370ac787c7c2c7e1e3f0f9f822fc3aee9615045287815e44996158fe287ffdcb0a0a334c62b8c9456d20af30ad98306ddda29150e50ac7f14104a0aad0fb187ffdcb0a1da30519a6315f08ad7e50436856f43b7a0bbd0bde87ef43bc609170e8b830dc2c6e168f0e8f832fc135a0ae34bf482e543dbe09770f1cbd06410ea1e4918678233c441288190f0285f7499e2b3250617b3f942e66177315b4b04639fcb1fc50fffb96141466b818ebf2c2ab43ec6c6e504c18578c112e0a970e9b85cdc2f1e0a9f055f856b42f5a0b9505bb87f14104a1fff72c2828cdddca3a0b131587bac13d61deb0b99822cc3d660b330bb987b2c17962b696d128777c3c721fc50412b9615318adee50fb485f74aa461e49043a8882474964cf10eaaacc943bca1e2f0eec8f89bbdcb98c57a0c85b3bddcb1fc50412b9615318a1e050602858142d9e09ef4d34879bb8dcb0cb10fe2820943ec6e5854c62a0d943f1a084d06268305c2c2e0bd70feb87c3c3c3e083f049f82e542ceeb4e50f02830142c0a174f0677a69a43f5db4e58412878e43f8a08250fffb9614146698c56bb287da55ecada250b9682b7c2b560bab043a85ccc15661e49110482ccc3f560b0b0af5933c4aa46b32552226bd963f8a1fff72c2828cc154afdf8ebb2c7f143ffee5850519a63142e9ef41961fc82b7c3a5a15ab05d585ccc15660b33049587eac3b962a7f1549b70e522a18365f532b55943f6e17770abb82e9c2b2e16b767e2b689444d28a24eab2c7f14104ae5857d3285b9c3eae0cd7050782c7c2d3eb165045287814129e16397afc6c5963f8a08250fffb9614146698c5719282a9456d217730479878e42e660ab304058242c13960cb30635a4a1596a2094f449c82dbbf4cbf265064b82cdd9f8acc24f532c2ac43ee216970bd3bc99618021fc5041287ffdcb0a1da30519b0194114a1e0546fcad1942c820c610ed38799c2c72ddf8da32e6315d0ca84650ad38545d9df21fe6c232e6315984a1691051bb891418ade865860085ab42e921f4904648332410ce1797042b87a3d4849c0658fe287ffdc64a0b890fc482c94154ab7a504338299c2f2ecfc4dbd2e9e95bb4a16910ad3b3f134f4b0c010558a631418c215610eb08769c162e5bad71d2821d4727e71fd30009375c3ccde3a58fe287ffdcb0a1da30519ae924102ddda58400832c4104a1fff4c62a12959f8a166104b08545c14020d0105ca878e5d94a8b2554d28599de832eaa4d4d2c7da43f8a1fff72c28768c146698c54d5282b5410ea2b3f4fac88824749609cd058ab9295cbf282b90495854ac2cc61733045985b2c2d5615ab12b485fac8a021de4cd52c7ffdd54b1fe705dab5c943f8a1fff72c2828cdc94a092b0a9585ccc11660a1b0595821ac2fd6a3d0f652f9615318a2a7f1d25821ac1166152b48a8b92963ffe09cd058a82ad3094b0801065882095cb0a98c504c887644146e1e394052bd0642bae8b256792a3c94f19e2a7ec052f961418ae17dd7792821d5e649ef258aeba2c959e4bd7254792c7ffc139a0b1505fa75c963f8a1fff72c2828cc11560cab0b99822cc3dd60a1b043585fadbfa20a62c592c5a355389f325cc6296f7b664be5850ed1a63156971e3258fe2820942ffe1fff72c2828cdaa8a952506308569c2dce0a170a8b85c5c3c72a678ca92c5ffd644ad92505338283c111ecc250ac7764962ffec1250f8b854dc3e3e1e3f045f87f143ffee5850519a6315b8f1c1258471be1153c4a0893058bbb5133c4bbfc56d12bd894129ef02505a77d89615621fc5041287ffdcb0a1da30519858e5944a1f716efc768963f8a1fff72c2828cd4e71))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107)) (b8 : f 8 = false) (b12 : f 12 = false) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 24, 73, 79, 84, 136, 145, 184, 206, 213, 215] := by
    by_contra hno
    have : (pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 24 ||| 2 ^ 73 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h24, h73, h79, h84, h136, h145, h184, h206, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b39 b42 b68 b72 b92 b103 b106 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
