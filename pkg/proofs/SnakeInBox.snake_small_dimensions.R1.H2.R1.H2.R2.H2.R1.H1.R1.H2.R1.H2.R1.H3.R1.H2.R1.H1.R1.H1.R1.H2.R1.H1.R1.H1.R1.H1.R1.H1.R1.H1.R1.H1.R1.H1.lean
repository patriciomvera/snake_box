import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(19,true,true),(35,true,true),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(19,true,false),(35,true,true),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9329238147) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 88520954929301) (.fork (leaf 119307280507029) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671579275))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189))) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130304812884139) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770711055)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 132504104607919) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 100617327796375))) (.fork (leaf 135801968418967) (.fork (leaf 135801968320663) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953542185))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 52232104501263) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364644900102929432590) (leaf 122609573945487))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 53331750395921))) (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045637) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287332425))) (.fork (leaf 66526963769417) (.fork (leaf 136903762026649) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 59930430972003) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 110016824881924623630630988))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 132507192107185) (.fork (leaf 141303419363561) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4456887) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4506085) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11677319187))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 16107044883) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 11543666732)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 14227767363) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 16643981403) (.fork (leaf 16107044971) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16107069552) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 113) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (leaf 10939883651) (.fork (leaf 7147429601283) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 39033266823171) (.fork (leaf 109412615250051) (leaf 40133852209159)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261243017))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 85221748859011) (leaf 42334217805837)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 26939175837705) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 29139004465157) (.fork (leaf 86321931657349) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 119307817394313) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 14698111115))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 53330676293657) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 88255274414894044227608610))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 92919941079177) (leaf 128104447402121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460010125) (leaf 61026184060943))))) (.fork (.fork (.fork (leaf 61027123585039) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 129966536164050399005032590) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 92487031319406406334308370) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 131781917195878797998850196)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 105015642841239))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 35737953558581)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 138001260109979) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 4362592305) (leaf 4362575905)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 17248559295) (leaf 17248559289))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 56630687948871) (leaf 127007486173319))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082829) (leaf 61029271330887))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 132505178595473))) (.fork (leaf 132505178579089) (.fork (leaf 64327135158341) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896928613806145684) (leaf 65426781003847))) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 119311307448473)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 6644326435) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792233005) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 69826438291535) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192058031) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 141303419363565)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 68727329300565))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 134705544077493) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 69826975162455) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))) (.fork (leaf 66528440393833) (.fork (leaf 66528440295481) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 136905775554793) (leaf 8389615707))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 17114816747))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243663455) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4276501) (.fork (leaf 4276503) (leaf 4227357))) (.fork (leaf 4309291) (.fork (leaf 4276531) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4243787)) (.fork (leaf 4309323) (.fork (leaf 4292943) (leaf 4276565)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4424073) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4456873) (leaf 4489645))) (.fork (leaf 4473267) (.fork (leaf 4473269) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4456903)) (.fork (leaf 4489679) (.fork (leaf 4424153) (leaf 4522457)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4456951) (leaf 4522491))) (.fork (leaf 4489725) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 1532043) (leaf 1597579))) (.fork (leaf 14228217940) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 14228283476) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925267) (leaf 16107331696)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 1532067))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14228414548)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925283) (leaf 16107462768))) (.fork (leaf 1990819) (.fork (leaf 16644333688) (leaf 94569274638376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 15771992108) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 12214362166) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 131953610063926))) (.fork (leaf 1597627) (.fork (leaf 14228611156) (leaf 1925307)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 1990843) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14228676692))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925315)) (.fork (leaf 16107724912) (.fork (leaf 1990851) (leaf 16644595832)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 131955086458956) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 16309190740))) (.fork (leaf 1925339) (.fork (leaf 16107921520) (leaf 1990875)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16108052592) (leaf 16644923512))) (.fork (leaf 16309420144) (.fork (leaf 16644989048) (leaf 38521847846)))))) (.fork (.fork (.fork (.fork (leaf 38656098346) (.fork (leaf 38924746820) (leaf 39058980934))) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 40267268206) (.fork (leaf 5456447) (leaf 5538369))) (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))))) (.fork (.fork (.fork (leaf 46847615557) (.fork (leaf 47518786119) (leaf 5800635))) (.fork (leaf 48324190793) (.fork (leaf 5980881) (leaf 49800766029)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 19 (by decide)), ⟨(sz.scStep1C 6 (by decide)), (sz.scStep1C 7 (by decide))⟩⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x9d071d418ea04740875801d07ed41f680f6b86ed02ed407683b6b06da02da866d026d7806d07ad41d6a06b41ab582ad00ad43968196b812d062d41168016b0f9a079a81cd06cd7c1668066a1d35069a029ac3268126a01341e35c1c680c6a1a340a35808d070d41868086bc1068006a1fd507ea03eac37a817aa03d41dd5c1ba80baa19d409d5807507b541da80dabf0d6a056a80b5439a819ab026a0c6a8235003570faa07aa81d506d560b5403550eaa06aaf02aa0caa8255402a83cab072a032a869502957012a0e2a831501156085400550fca07caf81e506e54172a03941d958365016543328132b806507a541d280d2b0d4a054a80a5072578325012541128012b0f8a078a81c506c57058a018a87450345605141915048a008afe1e140e15030a86850285602141c15060a020ae081400150ff207f2c0fc837ca0be403e5e1de40de502f286790279601e41ee507720372e1ae40ae501720e72c19c809ca18e408e5f00720fb283d940ec836cb05b201b287590359702b20cb28259005961e640e6503320d32f053201328719418c808cb0432003287e903e9703d20dd282e900e961da40da502d20cd2fc1348034a1ea507520352c3548154a02a41ca5c1948094a18a408a5802907c941e480e4bc3648164a03250e920692c0a48324a09240125c3c481c4a06241a258289008943848184be04240825001287f103f1607c41bc505e201e2e1dc40dc502e20ce2c1388038a1ec40ec5e06c41ac505620162c3988198a04c418c5c1188018a1f440f4581d106d141688068bfc3a881a8a05450ca204a2c02883c8a0e440645c3488148a02441c458311011141088008bc3f081f0a07850dc205c2c07083b0a0d840585c3308130a01841e8583a101a143508150be02841c85064281210221600841f0507820382e1b040b0501820e82c1a080a0a19040905e01041e0507028181068160a0402050e020602e0404080500020ffcc1ff00ff21bf80bf9f80fe077e41bf205f819f9827e007e43df01df381be06be415f005f30e7c067c813e063e7823e003e43ef20f78077986de02de406f03af3835e015e432f012f300bc0f3c839e019e7c34f014f202790e3c063cc08f010f200781fb9c1f700f721bb80bb980ee076e41b700b73c3370137201b81eb983ae01ae43570157380ae072e4197009730c5c045c802e07ce7f079c039c86ce4167006730e9c069c814e064e7049c009c878e038e606381a39051c011cf0e1c061c810e4107000730fec07ec81f606f6705ec01ec87760376605d819d904ec00ecf87b603b640db21ad80ad980b60736419b009b386360236401b03eb307ac03ac86d602d6780d6075641ab2055819598256005643cb01cb381960696414b004b30e2c062c811602167e00581f9907cc81e606e660b9803990ecc06cce0598199904cc00ccc3d301d3206981a99e0a9802990e4c832601266089800990f8c078ce07181b19058c018cc3a301a3205181919f048c008c878641c300c330d0c050c808607067060c020c8206000661fe80fe903f40df4f05f401f4877a037a605e819e904f400f4e1ee80ee903740d74c15d005d21ce80ce9ff02740c74823a401d03ed307b403b486da02da701b40eb4835a015a61968096900b40f34f07340334869a414d004d30e340634811a021a700340fd483ea01ea61ba80ba901d40ed4f836a016a4335209a801a987aa03aa40d50355382aa00aa43950195302540c54822a002a787ca03ca40e521b280b2980ca074a41a500a53864a024a402503c5307140314868a028a7e02281c290614810a020a600281fc907e403e4e1bc80bc901e40ee4c1b900b9219c809c9e01c81ec9076481b206b260ac802c90e640664e04c818c904640064c3e901e9207481b49f05a401a4875241a900a930ca404a48052079270724032486920292602481c4906240224f0424002487e203e2607881b8905c401c4e1d880d8902c40cc4c131003121e880e89fc0d1035120a8901440e44c1910091208880089c3e101e1207081b0982c200c243a101a13c0a103212090900840f04c1c100c121a080a09c041038120c0804098202000243fe01fe3e07f01bf105f880fc077c60df005f10cf804f8e01f01ef107780378c35e015e202f01cf1e0cf004f10c78823c003c61f700f7103b80db8e0b7003710eb806b8c0ae032e209700171f879c039c40ce21a700a71809c071c418e008e3821c001c43f601f6303d80dd882ec00ec7876c036c40b6219b009b1806c07ac41d600d6386ac02ac40560396306580258862c022c7c01603e620f3103980d98c166006621d300d31c0a60326209300131878c038c40c603463c146004621c300c31810c020c400603fa383f401f4437a017a301e80ee8837401747f86740274403a21ed00ed181b406b4415a005a387340334409a031a30468006887d403d4781d406d4416a203501d5183540154432a012a38054079441ca00ca30d280528809407147c18a008a2085100280fc8c1f200f221b900b91c07203b220d90059186640264403203d23c1d200d221a9105480148c3920192204900891c01203e220f10071186c402c4406203a23f0688028886444122002230f080708818406847050801088704030460410081100080ff0f07f003f086f8417c007c30ef006f081780678704f000f087b803b8606e01ae105700170f87380338409c218e008e1803807d841ec00ec386d802d8406c03ac306b002b08658025878058079841cc00cc30d300530809807187063002308218001861fa00fa103d00dd0fe0ba003a10ed083680168619a009a100d00f50e0ea006a10d500550c054039420ca004a1e08a000a10f9083c801c861b200b2101900e90e0d2005210c900490c02403c420e200621f0d100510808843840184302100410800807f0707e003e086f002f0603c01dc106e002e0f0ce004e0807043d801d8303600d6082b000b070e60066081300630608c000c10fa007a0fc0e8036820b4101a00ea0c1a800a8219400941c02803c820e40064186900290404803883c18800882084100200fc0c1f000f021b800b81c07003b020d80058186600260403003d03e0e8006810d4082a000a061c800c8102400440e00801f0107800380c3600160203001d01e0d0005010c800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35710bea4faa61afa0ef311948bd2476420ca707538369c1a8e0cc706e382adc3fae08f71dd08398c12c609929794c2f5c63220d4716484eca648a22bf09594c331c3fad33299414829da46530d7d07798354c5e920cf29294c28cc19e539298400825f41e1a0875063a8380c18820cd90be14e8a6117a0d689514c39641e2a09249114c378c122a17f89614c2f84151229b106984e0a611462a489414c331c136d3029842c828924053080104a483b4419a20c41059582aac1e560eab05b58386c16621f9106144e7261afa08f31c64833ca43930cab058d836a25d930f0906a04db261afa0d7705bb8351c1e8e08770713823cc19e608891c64c20cc3f660d029864c5ea41a4e0f470bd34bd261802087704bb8351c1b8e094706538229c764234089aa4c30041a9209b106d88312262930a0906b448526156e09b706a38331c1aee0a771dd04a9261a460e029924c252415e60de505f28874268930d3306a5491261bca17d49c24c3dac1956095a9824c3d1c15ee0d4a9fc4c25f415e61fa304318298c1e3e0851049882dac1ed60f2b06558356c12b6318985828395419f13e898400833ec13f60f2b06d582cac19d60931069882e4411c20c409244c252415e6096506b285f5241130801059583c6c1d7617bb0620835a4149a0da105564f4263fba0d4a9684c252412fa1fff077083c641b2232090bee8379419520af905e082a0c16c53209857983e2c17160af89604c20341a053409912888f4248130801060d8386c1e560eab05b582aac1a6227f1847083b8418812bf1941889344180226d111e84b7c6187617d49af8cba84180125f184a482bcc18d20cbd05448222c62c20dea9b78c310c1a0526f184a48fdc415e52af187a382f9a65e30851042282cc279e30801062082b441c620d3104228294261e31f910598483c62fca084a9fb8c2b741dba21d09bb8c365c2f2e0d470663835dc136e3d718fc98aa042f2535718579820ac1856088a94b8c2dac19d60f2b06d58361c13f626b1073e4e9c61de60cf31cf08c70413253c71840082cc41a6208c106508310250e30b6b06f58b2c240e32db1073e83bec13f60eab06d585fac19d60ba506228b2c25b630ba506228c6c4686229b193d085faa63630949074482a2419520c69061449ac612920af3045e83cf445630c2905ee8222a59630e890544825241a620b310434822a418513f3186d183a8c1a05373184a482bcc18360d8706148222c1dba08d319304d4c678c2081c9298c3b442f220c289498c2bb469013131866585f5242630b3b045d8b8c61e560eab060d8e8c611d60efb1918c39f444633431053e4f0c6138e210114184d0c612920d3113e882cc25063094704638351c198e087707bb8ee824fa30e690754830a257a30cc707538ec8247a30e490778835025ba30b3d069e8252415e60ddd04ee887461852088b068d85eac188d26d192688292444a20d0906538a0841a8e08771dd049346124e08a706a38371c1aee09771dd04bd4613e20c489ba8c5f84191a0b3b045d832ec1e560eab06d58361c1df60e87073e8f94414f9215184f8839227ca30af30bd28f98415460d731528c362c64a30f4b0445489461a920a490724834247781245186008352417ae1fd7061b8351c198e0dc7049383a9c138e0a490724833c41de235918594834241a813991957085f8419193191860082f5c186e0d4706e38249c16ce09c70724836e47923092106a04b2461802092705b38292412c2309184a2826e241230d47055b4fc463f8a28610462821cc157a17ca9588c2bcc10560c2b05158222c157e0d8705c383cac19560b3b073d82dec6022097706e38229c78220f6106464f04614920e4906f882ec41d3a0bbd060e4c04619e608f305a983ccc103a0bbd054e4ef86156e09b706a38331c17ae0d77053b88c824bc3093d06564e786128e08c704e38351c198e0dc7043b83ddc186e23209570c252415e60b3b045d83cac1d560c1b06c383bec56c20e7d053e8bd861dba0add13b0c30a4197a088a95b0c25241bd20be906144f58619ba0e7d04668860415f53961859d8222c62c30f2b06c3485861b560cba9f30c5e941546088d05b98e98619762a6186d583a1a64c3081d073e8f18612f60cab057d4d1861e7624618655825ea70c30eab077d4a18618020d490578823c441412fa186a3835da6f4317d306a549e861d5608ea9dd0c35f41de60cf3047985f4c106635a19d6082a2a4b430d7d07798264c46420913070989a825d4308110508835024d430c7705458340c1e8e0e33071b8390a59430d7d0679823cc106639c09450c5f5461430c9506144828616520d4107538331c118d2721842a832d276430d490ff4820641651232195e083bca7a430ef305eb87f5c1a8e0cc7055b821dc1eee09930679823cc2fa623c09d10c3bcc156e09b706a38331c17ae0d77053b8a70270430ae306814a0861a920d77047b8351c1b8e092706d38ab0277830cf105944af0611e63dc111e0c3b2c15153dc186be833cc11e60bd31ce0c7f0c1a0529c186798c7067d820c4b05454fb061afa0cf3047983e0c75830bb306814ab0616520cf1072448b061bba0c289e60c2bcc1af60d87054e8e3061a7a088a9460c30041afa0ef3053083c241a120961152085e4c156e09b706a38331c1cae09d705eb82cdc2f2e0e6d1ec083e3413960b7505118340a54830d4907798244c16260a8b04f187e4c156e0db706a383b1c194e0b17054b82ca414aa0d15065a4ce061956097b060e4f606180209bd0530834241ac20ebd07364c6061e560cfa90c0c32ac17753e81879582daa5d030b3105dd89a0619560f6a9d40c384c1a052a8186be83bcc15c609e314804b206167a0c289a40c7e4c2f260e1306be83bcc1a060ce3048982a2a6e03091304f182a2a76030d7d05d18268c1a05230186be83bcc3f26179307718378c52030d03050982a2a42030dc7061b4f8061d560e1a9700c3bcc1c56092b05454e80618020d7d06dc826e41b320b99076c827641a060d41061b8371c138d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94704638271c1a8e0cc706e382adc1eee0c3711804e4d6120a0dd0949ac3cac1d560efb073e829f46c6b0ddd04ee8e0d2746b080104be833ec1df60f2b075582cac11763de49c1ac252415e60c1b06c389d827fab09490598834c43f220e6906144af566daa080104be83a0413020d81124a8ea5443ca0e0317728248c3f6a0d8c9b6ac200412fa35950420828641c3209cf124a8845419f60afb077d827ec1e560cab0755836ac1836087b06bd8361c148e1f9b067582a8c12920af306c687ed413da2055065c8335416aa0b31069887e441e9a0c29059e821a4133a0cb307398212c1115205584a482bcc1bba09dd05a68b7441852088b0718821a41966099c9acac200412fa2b1507c08925443ca3a9507018248c4d2b0bf504c64ea5615e60bfb0ffd83cac1d560cfb07c38dc52492b0af3059d822ec612b0f2b07558361c1df63715873e829f413ba38c0958ac81945c2a080104be83ad4136a0c8d045d83aac1df62115873e8b74414f92e1584be8ef9419aa2d6507018248c482a098d06c6831d4702924159f5282bca702b080104be87fd413860c4117f2c35cc16560f2b04434ef961002097d1872884c47bcb21e507018248c4bcb098d06c687fd418ea0c4090f2c21d41e460d8c9772c25f41c06092305fa83acc131a0b3b045d83cac1d562619077d827741cf930e5859582aac7ecb0f2b075582dac19f60e1b19184ad961002097d075a826d46ea12d65843a8e6926acb0bd70feb8351c198e0f1707538f99676420cb49732c200412fa0cdd0fda8f5841cfa0db50726833ec1e560eba9232c35f41de60f83062582cca40cb0949057982fec3ff60f2b0755833ec1c360f871ed2c39f414fa0ddd04ee89d82734b0af3051583c8c1b1a3ea5859d822ec19760f2b0755836ac1b0e0efb0743839f414fa0d7304ee8c942514b22b906204c2961c360c289052c30043f820c21078e4dc9612fa0d87119283e1a564b0c0106088c9e2464b0f2b075582e6c3ff6364507014e49618020d7d07798e8842f263f45043b831dc14ee097706a383d1c198e0dc704a38329c12ce0ce70bf383bdc2f4e0cb7064b8229c7642370506a08c91418221fc10be087ee410923cc50fea8252c190a0e85054585f8c135a09030be58329410713cc586a483bcc196a2439042a82ca415160e4b0bd44fd161afa0ef31d228991417ae17d70feb83e0c18960d4707a38331c1e2e08b70ff383a9c2fc63b2119224d916194625f89322c299419e53a458779829945381324586a483bcc1bc60a8b042a832d41c2a0ef91822c2ca43fa20e849fc2cf6e4156d2f8584638eb645c012785843b83ddc186e298499c2c234c109523858400825241d120a890fd8821c459f1298586328e9c2630b0ed304cc486161f060d029f42c200412920cfb04fd83cac1b560b2b060d833ac16620d3105c887e4413a20ad10614839bc10be0c409b82c30041de60c610fd08c2e4150a085519dc87ee26a0b080104a482fec3ff60807079583aac2f560b6b070d82eac1a620c29046883102780b0949060d8d3e451b1240586148222c3fca3005874a85f52400b0b83075c4ffe65b720b9a97fcc252416d60f6b0795832ac18360bbb061482b341d5208cc92fcc2a641d7139f984008252415e6088b17ac8361c188e0c41079585eac16d60d1b11dc834c259f30c411a7cc2fc4185124f984be8d6e41d7128f98454833e46ef120f98400825f41c323d789bbcc25f415720b3904418266266f30cd304f28212a7af3080104be828641671257985458340c56520f7698bccc4e41459217986898215413260cb506db83b1c152d2a798676824b264f31fe106a0489e613c626d89e3cc22ac15560cab075587eec13760a4d0656481e63f2a0b289fdcc365c1a8e0bd706bb8b8046ee12bb9982483ada67730de3054548ee611a20c289edcc351c2fcd2db987958306a6b7334b910dc496e6773226b89cdcc2cc445320eb898dccf264157121b984518380a7d730c01069082c84144926b993f88200275730801047082ce445730aa106984f2e61e560bfb07014d2e612fa0eb9046182ce251730f871ab84c2e618021fa10630826125e73080104a4833ec13f60f2b06d582cac18360ceb0620830a413220b30949cc34f414f931398fc98315c1e8e0eb6971cc33ac1b5609fb1d1cc2cf414f92a3997d0821da64730b31069882e4440512c3987958361c6ae1243986a482da41ed20cb4981ccfa041ab520398400825f418060a0307a785ebc2f7e089f0bf08cb6465e20c411dcc82daa73b30ef30679823cc594217d3076587f5c4db30a8b1d6cc331c1eed2ad9860d830a265b30b91063a8278416620bc107b5832ac3f5528d984a48306c1e363a2906144bd6616560aab079583aac3fb60f8710d448d6610660ee306798cca413252559860083a141cc20c8498acc82645cb20acf11944b96664b20d4f17a4894a274b317d5152cc3cac3fb532598600835247652094105148e664573224d105248db247742087706a38289c11113b99879582caa57330bd70beb8351c1e8e09270713822241491399987798b26465320bd706a3821dc19e608f30be985ecc15153299926888542453308eb1e4cc3aac3f352c9986bb83ddc1a8e0cc7043b87f5c7391209986008352413d20e35059a820647d520e1104488324417ee080f078782a3c109e094f06a78333c159e0e41120c4986612fa087b05fd827b41c060bf51e604b06611163161067d4906640320bd706a3821dc4a5120198779826f449a221491294821dc18ee0d4707a382d5c1aee0be7074b8335c1dae0af71e748322c5ea2098906f688ba4147a0a33068e48ba619da3d709e74c3bcc15160e8b111485f4c141e3da905798263c1eda0851149885f8465e20b6b07b5833ac1e560cab06d582cac1d760bfb06038361c177609fb1ab88222c4f52099306a587f8c11ba0d2d0589839f418fa0e4d048783d2c199a0d0d1c9449ea61de60ce30725823d413e20f1c9ed4c278c7a112da985cd87e6c1e560eab06c3830ec4353) (ReplayFast.packedGroup 6 0xf2b065583aac1b560d8706ed830ec1df60e8706b982dcc11a60ed31bc14af0e1002094904be82bcc1d6a0bb5079f82c0419fa2b4304438321c150e0e870795832ac1d560dab060d8361c1536097b061d8216c1d720999076983874103a0ca9056282b7472052b438579835cc16e608d307698890c13320eb905cd85e6c3f360f2b065583aac1b0e0ddb061d83bec6f05224385798326c15360e9b0795832ac1d560d87041d82bec17b6378384458232c1e9617d5043e83b743fc93d8385c183a641d1a258385d083102730708010760837041c39218384008252410fa0a1d040e8270413320a710562830a412d217d49a41c252412fa0af305b98bbf415a608d3076983b741c060bfb0ffd83cac1d5609db0fed8386c1f0e24049c81c30a4600a088a9881c252412fa0cdd177e8221c190e0e8704c38e2d41e560cab06d585eac12da0b2b060d83aec17f60eeb05dd825ec10b6081b11c2839341c060eb9054c82b4c17060e83074c82474139a08a904b84bbf612fa0af306b982dcc15a608d3070182fec3ff60f2b0755833ec1f0e3251043e483f612fa327d077e827f45afa3b7d842d8a5f41b5608d3074382dca5afb097d055c8de741b862fe494bec2bcc1736085b0795836ac1b0e0e870445822cc1ae5327d84be82bcc7fba1fa305318b2f41e560b2b15de4c1f619da0dbe903ec256416b2099f06ca85e7a4f7b0ba118dc4eef63f360ab895dec86f4677b08ed1c2648ef6194e209107538369c198e0dc70feb823dc407921bd8400823ac1d561f9b045d83ae415720f19181e83102797b0f6d19784b2f610020b6b05cd8396c3fb60b3b044383ae415720d73078c8a0f4188208ab0555832ac1d560d9b070d82524747a0de506bc830a45c7b0a310768826cc15b13a3d84a485f5419f20e250bc88c28415b1343d866e82db41cf9383d84768c392507b0801181ec2e846cb9203d9d808f5c27fbb080104a4825f415e6325d075c82ae41e32335d079587f6c19f608871706835cc16e60e03046985fec3ff60807065583aac2f56089b070d83e1c1756088b06208232c1e9609a1055085f5410fa0d6904d4830a266bb080104be82bcc16560d7b05fd831041c060ba104d08294c1ca60d9c9b2ec23b41319265d840e838741dba0970992ec25f41736085b0795836ac17f60e8717068380a60bb0ad3044c82dcc7d9a0eb89bcec20041d720ab9078c8ce7611b20c4091cec25f411be09df124487f6c1876299d879583aac17f61f9b05438380c15720dc306b94aa761292097d057982d741eba0c7f06bf821f41c06309d995a833ea413b08eb05184fc761afa0d4b04998ea024e3b0ced048983a4a563b24f506be4cc76107e0e3f079f8c934157d351d85d68b8724a3b0949060d8356c18520c95076882c125c3b0d4904de820b4145a0ba9061e4c8761d560aaa910ec872417d53c1d84a482bcc1eca0f79070f4e0761002097d04da82ed410be083f1e604dfb61a92082d051682ea465d933ed86d6831cc2f953ded8600835f410b2082116768340a53db0c01055b83adc1a8e0f4704a382f9c72ea0d409576c7eb41dd132ed8779826f414960c3c9676c20341f1934ed877983544107a27cd05454c3b618020d4906be83bcc5b1a2735055b83adc136e0db71af88351c1e8e0cc707638329c19ce0bd706bb85e9c17ce0af70bcb82a5c196a2dad043c85fe41bf2095106a887e641a820b2906818342418aa0a0d07c482a2c1f1a0bc50fe68352a5b5b0d49077987e5410aa0b290545823c41aa2083d0bd44dab61afa0ef304898384c4af132ad8bfc8ac343f253cad8600835f413260ab7075b8351c1e8e0947067385f9c17ae0be70bfc87fe410f21f990bcc826141a060bd906a04e4b61afa0ef31d908d594194e09a706d38351c1d8e0dc706f382adc19ee09e7047b8264c7b1a0a8b06898284c10f20d030fcc837e24f9b217912e683d1c15ce23cd85f38fad27b9b35cd04624b7361bc20c409ae6c2e54165125cd87798225c1d6e0cb506e58264a7d9b2a61042d4bb362fd226cc9b66c2a8c4d9b0c45047685f841002097d1098826341b1a09b517a6828641b820b8318068f0325e9b080104be8a9341d72254d056085e6c15fa0cab069d835d24a9b0c45047685f841d7221310fcd826341b1a0eab04758f032549b08ed11264c93611da2b649126c5f8415460c451cdc4d13619da0e1306c94e1364262098d1e0683632409b0df90442832d25f1b0b6b067583cac1b560c1b04fd8a5c414f93d8d8fee8d1225b1b0be3077687e4a4b1b097d057987e8c18c60acc90c6c264418513e8d9346825225d1b09490454829424d1b0e69045683742551b08eb077d888c2451b288d06a38379c156e1ff9049a8264a511b0d490653835dc16522e01070a8264c3ff22b0d957883ada661b0ea1062048c3612920e7d053e83aa468620a51060d83cac18d5210d873e8a83414f92e0d84be82bcc18a60a5304b94a8361dba0add1c1a48836169a0e7c9e06c200461ca0d31137a82cc2701b0add1406ca4e41115300d86ba83dac19560d3a97fac3b74590137f5859582aac1e560eab070d8a1c247eb08011d7a85fac3fd60eab06d5823ac19760d310598826341b1a26f58750899d275eb0e8905448f1c411d60eab045d8a3d269eb087506c6493d656ea0d029c7ac83d451eb098d18ba8363241eb0b3b045d83cac1d560c1b077d8aed256eb0bd70feb8351c198e0ab707bb8b804172539758bcc825443ff13175840083a24151209c106d0831024ceb0ac106204e9d61d520e7c953ac35f41de60ee306f18340c17ae1fd706a38331c1e2e0f77170089c84151537b586a48329c40f233b495dac92d41cf933b586008251c19ce17e706a087ee44ab139b586a38339c2fce21b58fdc83a127d6b08790bfc4bad610020b6d12f249ad6162609849d5ac21e417f12ab586a682ab2656b0f2b05fd48ad61ada09f504c64b2d618b617ab055d492d663620a7c9c5ac221c526a0a86985ac35cc16e608b3179ac234c1115373597008d2024e6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ab046c82eec1df60c5b06208c46c1d720cc107268333268f70f6d119d83a941daa09a50bd282e7c2fbe0d2b042e8200448b63cbd0598834c41c3e0e9105c883d441c8a08151bed8310415a20cd1064f8365416263cad06b18b9941abe095d18ac8b264724928bb840082dac17363f3b869882a841571373b866e820724e770b23115a82ae41ab20dd0919dc200412fa085d174d8387c1c8a245b0598834c4172237db062085fd4154230db05518328c164617df0701834ac17f60f2b059d832343f6a29db06af4df6e12fa0b2b05d583cac2f560b3b04038e76c1c060ca31a7a4e76e1646269494edc2004188217f505508334419420c9f05898a96c61b60aa3065185f7c10ca095d18ac88d647eb530db855c8b2d413193f5b9aad83cac15d60c9b05cd8236c1a0e0d711bbc8274c1389355b84be835f415b60bfb04928380c173e0943164c8340c724a3d20952dc25f4151223f506f58328c16463cb8922dc25f416d608eb1ecd83cac1d560875059582fec11760e0305918bad247372a391cec4f66e12fa0b6b047583cac1d560bfb045d836347d370ca3184d4ba6e12fa3cbd05b583dac11d60f2b065583aac17f6095b0fcd8aaac4136309b85918380a4137097d044c83ae416060f78938dc25f41afa089907018250c1a060ae306198390a4a370f1906c882de2523709d106144c46e19ba2a1a908dc251c118e0d47066382adc1eee3d70950dc25b4127a1fbc910dc5e4c6f561f92960dc30041afa0ab704db8351c198e094705eb85e5c189a084d05ba83dd41a060a0d06a04f7ae2f2637010fc94d7ae56d60ef292f5ccbac3f260ab704db8ef841a8e0cc715ba835dc14ee2e6a9575c8634188132eb9d1082b8c13c636ad0bc94d3ae19ba0f6d1fea87ef251d708bd0fde4c3ae13de1fef16d4883e25ed70d7d0bc987e4c3f86218495b5c2f5c3fae0d47066382adc10ee0f770bc987e4c19e608f3062588f025cd70d7d0779833cc11e60c330fe98d68244d70a65104c8eca258d72bab0bc98e76410ee0d4705eb835dc69013fab870482c925f570b3d04ce4deae13c60ae31b564eeae1cb2090495d5ce88442923be115ba4f6ae16860e0296d5c35f41aee0f7706a38331c156e1fd71c1087e4a5d57080104a48244416220cf89555c2aac3f361ffb075c82264495534ab8689832124957097d1bce8380a51570e1305114c2ae14ce0a17062c828925e570af317c98c17448a63e2b107c82e6c10b60f2b06d58361c1d0e0d7305b98234c4e953e2b84008252412fa204b07c0832c41d6209c9044082b2476962acb0795825ac2fb60bfb06c38391c1c063b7d075c82ae41b860f590761835641ae60a870755823ac187617d51a69835e415960f3d06e8828c25597097d057982e6c3fb60887055c85f541ae60be506e18832e1c061ffb075583e1c4e970cb304454ed2e12fa0af31d2583cac17360887055c835cc16e60dc304658234c7c970e03044587fec1d560f869d25c25f41af60bfb07018edf415720bc306e1836727097097d067d8a6741df5204b8400825f415e621d3075a82ed4111e0b010540837f4526608d30769889cc7be62e0b1645821f419f60efb079583aac1b0e0a8704458232c1ae52c8b84a482bcc1996088b06c382e1c188e0f2b065585eac16d60b9b073d8221c1b360d1b055c830741ae60c290712822a415b20a0505184b82e15e63ff3043e8d02c1ae60f4b04458c92474b20d869a05c221c150e0f2b07558e0d4187624489ff9c252419f60dfb079585eac18360e3b1224830a27be70949057982d246ce6397307958266c1ab60d871c1a8222c10fa0afb077d837ec19560eab0bd583bac12f617eb0fcd82a1c1c760c1d075c82ae41ae617d504b882d2c15660a79054482b6410d20b049cb9c2bac1cf60cfb060e821f44be209709b39c252415e60969074a8b06410f92273857983b745366088b13788361c170e0f2b065582dac17361fdb04438366c1d720ab906b9896cc1c4a0c95056c496ce2faa0d79171e4a6ce43660cb306b9486ce12920887054383a1c1e560eab06d58306c13360f5b056d823ac1876085b061482d141d720ab9074a85f5414f20d79169982acc1a4a086905184b4ce15e60ad91c0e82d2c4a39293384a482bcc16e60887064382a1c1d0e09870795832ac1d560dab0bd58306c1b0e0eeb04bd823ac1876085b040d820741d720edd056e82c641852088b132e83a54151217d50434835e4146121d384008252412fa30d31dbe82ae45afa0dc304888344445c60d729a69c2bcc1116099505f285f5261a7080104a4825f415e6325d070182ae417f617fb0ffd83cac19560eab04438366c16b60f8706b982dcc11a6088b046582d2c15663fdd068882c441e020b05056c4914e12fa0c03050183d3c2f5e09fd1fee4be4e1002097d05798b88c66260c0306298394c1e9e17af047e827f45c1a325d04438321c150e0eb9055c83cac19560eab05958306c14d60a9b04bd823ac18760efb10c18e60c1dba0cdd06208294415420a309989c20041292097d05798fb8c1f0208b1055883ac412022f6304438321c1d0e0f2b0655836ac17f60d87072382a6c19b6097b042d832ec1d720ab91fb183874143a0b83056e8380c1332088b05e18370c1d8609c504c6839541b7a0aca9f71c2004129227630488834441c022f631171c2a1c1d56209c9671c25f41c060a990ff285f54152a0895056c4fd8e15a6318497b1c2dcc15a62b4293b1c25f457863963079582e6c110e0ab906b98370c69053963857982cac18360bfb06c38aa8c54c60b7310918bcd254c7080104be8321c150e0e87065583aac1b560a6b04bd823ac1df6085b043e83ae4157221a306208236415423103070182b4c1706091d1746828c243470801057983b041b82091d04698e3025547080104a4825f415e60edd056e830a411160e9510918321c150e0e87065583aac1b560ddb061d8216c2faa0eb9055c87f9415322923864c8ce741c05212386b9822cc69052e23857987fbc41f20b9b0bcd87e6c10b6) (ReplayFast.packedGroup 6 0xc41140383634131a1ff505d08bcda453f3571073e8d5c44d620a7c924fc25f4500e3806944fc380c12ea0c40904fc25f415e624ef0595822ac155609ab0795832ac1d560dab05b5836ec19f60b7b070d83e1c14f60d3111778e0f4145635710fd18318c129e0daf056f839fc13fe0a6504a4833b41b7e350f1fea8d3ac64720c2904f687efc133e086904ae8c5641626099d0799823cc7ddf0877053b8351c198e0d7704db8e494132522ef84a482bcc16ba0f5d0fde493be100209490579891bc62de32af06208cb3c16ba0f5d047f8c5dc3f7a0a2b0bd283bec70960eab0fcd8be1a62df080105798342c13fe0a2b0bd282a8c677a21311837823ac131a27bd0620491be14e62ecf12d78caba60df080119d782cc4737208eb06e083aac11760d8c99d7c200419820ac1075c8b2d41b1925af94d78aabc166129af87b5832ac177626af183e4babe16720d25056c49abe17220c7512c64aabe1722307c9957cdcbc62ee280705fd87fec1e560eab067d8386c1f0e3f2f9ab88aa341cf9372f84008252415e62e2f05ae83d743f7a0efb04fd83aac1b5608bb06758363415820b309717c200412fa27cf076a8cef442620b6b04758f66c131a0f2b0755825d41b820bfb0fcd8380c178608b893e7c20047b9e3d9b05608370473713dcf840082cc4677a0cc106aa823545b520eb890e7c2dac58722f8c9767c2004188224cf07af82b7c659f377716f383cac17f60d87155b4933e12fa0af3153b8328c62ee37770fd18318c14c6094f06d7839fc17e6390f05b583dac11d60ceb0795832ac1d560dab04358306c1e360f5b077582a6c12b60cdb06ed82eec160e1f9b045d827ec2fea0c8d0676825241b7e1fb504e98d43c185208d104a48d23c1cfa0a7d103882d3418d2096906b885e8412720e3905ac8a23c11f20f4506e287f92691f0d55046a83b54511f08010644835c4167a0d690fde8202413420b4d07a282ce419f22d0f84e2826626a1f1f9106ee83b32721f080104a4834c416620ea106508234419a2099f067682c4c1b7e1f911e5e830a41e3e0c1b050d8386c1e560cab075582e6c16760cfb05bd831ec191a17b50fda82d343f7e09ed073e83b541b3a3ab907998346414ca095d0479821dc14ee0d4706638329c2fce0bd706bb8325c136e3b211922896826eef0949140382fec3ff63505079583aac16d60cfb07c382cc46ae23a7498bbc252415e60b5d07ae831fc3f7a309d14034a9de1002094905798b79c1e560bfb06c3833b47b6e2ab705ae83d741d7e1fbd077d8fa241d560ea1045d826327b6f0af306858e6dc2fea098c9cdbc200411760abb109883aac2f560ed504758316c7e752ab78400825f46ae233bd1098823ac7b36098d075582e843fea1f9b179bc380c170608b8939bc252415e608290732825941aca0b6507b283c3c105e0a2f07378217c16be08df066f8277c1bbe0cc9076485fcc1816320704a688d9c1d4a0ed50bd282e941b4a17df06958217419da25d695ebc25f4127a0ef505ce832b419860db292ebc200411da36e718f38af1c1abe3d5714038328c17f60f2b063582dac1cb60b3b073d833ec140e0d070598829f46ece0dd3063c829441cea08c10646822741c393d57840088e5c18820e7506c68f66c167608bb069882cc41e560eab07488364412d60efb070f829f417c608150fc982adc1d6e0d4707a3824f419ce0be706e885fe4100a087891cbc200411420a0111338b79c193e0f2b05fd8301c120e3297070f82f8c102a29ed0fc94ca5e5e2e0899053a820041b1a3d9b055d834c42f560aa1062d822e25e2f097d0fff8380c3fea08d904c683cec11760abb065583aac2f560a6b0775825ec11f60b07047583bec18b63cf106e9839f414fa08b9060985f741a320b130be185e4c193a0ab7075b899741a8e0f470bda82f5c1c6e271a96f3c200416d60b3b1cf3c34c41d42098c98f3c29141c8a0c9f1f338387a6dcf097d059582eac1e5617ab059d83dec19f60807073e8a01c2fba0d8d04c6829d45ecf0bf507014dd9e12fa1fff069c8f07416060b6291b3cc71c6b8e17df069588e9c148a0e45064f8919c1c3d3e6784008899c1882251b06c88256c4d020b309133c256419a20d31181c8381248cf08011403823b417f60807079585eac16d60e5b05d5834c44a362a0691d3c7ffc500e0ca305fd85fec100e0f2b065585eac18d60b6b072d8281c1db60bab05b1833b410ca08ed13138d89c1c3e0be30fc982adc1d6e0db706a383d1c1d8e0ca70673835dc2f4e0be7054b8ec8416620e91040a832d42ff22dad043c4d89e1e320f789313c200418822ec707bc838e410020c790698833441ea20ca1064f8249416260b9f0bc983654736a0ab695e3c2574678f2bab1af585e4c47363d709ae3c28ac440e17d5152c82fea638f085d1f234871e138e2101108d4bb1e14a20b309b63c28ac2faa1fdb061d83cac1d560bfb0fcd82a1c780e24f89c63c200412fa0eb9055c8951c167608bb079583aac17f608eb07018236418820cc105984951e1002098d06c682e841cea0c409f23c23b4100229871ec383cac16562f870fcd8316c1d5617ab047582aec1a620d8d04c6825d466192f878400825f41d720ab905c183a647b3628a49ec3c25f417360b3b12c3c3ae417060d8c94c3c25f4510e0b2b045582eac1e560cab0bd582dac17360b3b145d835ac100e2487869889cec1c05288784008cc1c1e560b6b05cd8a2ec16620eb9066083102660f080104be82fec1c063607075c82ae411b20c410660837047b360b309b03c316c2f560abb1ced4a81e19a20c409903cd1ec1cbd22079c14825f2780f097d11ce8360c16e52407940383632700f22b507014a01e7d36097c9803c200419ba1fb51bed8dbec1e560b3b073d833ec1a0e0c8d06c687ef42fea0ca3044e83104183a081d07388374a6df7097d075d82fec66f60e030651836341e7608bb055d832ac1d5617ab05dd83bec18b6311b075c839341d0608cc99bdc200416462eb505fa83cec11760abb186d832ac1d56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x202904cf931449ca20c290532959429ca3350f0fc88ba02aca30801060d8386c1e560eab059d82aac18820ea10589832342f261fb5242887efa98a30949073487ef419ba0b130fdf85e4c14ca485184ae8aeaae0a30949051585e9415460a7d073e8e6fc1cd222c0bbc8dee44af2309ff051591e46707a316ebdc8c200412920a731204834c416d60f6b0795832ac1656086b078d835ec1e0e0bbb06208d43c185217f5059e83024173a0d690bd0838941b655e9185f88b0a2dd231fb51b9d53a4617222e81135755a4610020c0106df834b4fc420a0105a09a484438e0d4104a49d8441d4a0ed504aa82d54134a17a5109885e7c13fe2bc70fdf839d4191a0d8d057a824e4a62265a1053e839f41cd20edd06148286c19560d6b05ad824147d19531184a4833ec15f609fb179c83cac19560dab05a48256c19d6251d128d82cc41a62099f078f83a441ea20b1306ca82f8c102a3cacbb08c25241a92306f0551827fcf7c20cfb04fd8bce41e560dab0fd482d2419d6251d05988267c1b220b13078f829942f260be315e382adc1d6e0d4707a38329c1aee0e97062b82ca4764267a1070a8d3b2f7c34ce1317083cac183675e104c882cc411d60eab045d832341cea75a0baf0c25244a3a0c2904cf87ea416261793055b83adc1a8e0f47074b8315ceb42094905f6839d4191a08bb0755823ac16620d3133d0839a411ba1fbcb170c200416d60b3b059882b0419194ce1840082bd4161a65a107a898e84c2c20c1b079582dac17360e7b059883a44198208c106c882ce41e3e0a5905f1829943f262bc7055b83adc3f7e0d4707a38339c2fce0be7074b8315cd2c25961153c82374f2415961a9d0835f2d2c30bf90ffc821e43faa26b4b0b0c25241a9209bd061487ea41da20e6904cf87ef414fa0b13046e823542f260ab7075b8351c1e8e0ca7072b8275c1d2e0c570594839b4eb420bed33d082cc41ed60cab04ad8946c14ca0f1f1d9083af417c60d51070a89f32cf430d7d0748836441e3e0be31446824b4a7430a43067a58e8613220b3107b5832ac12f665213ad0c7efcab430a6515e35968612922409069882dac1ed60f2b065583c6c1ab61fab04bd95c841e520991329087efcc542099f0582834141aaa0e39073e832a4178162a186a483bcc162617d10bc982adc1d6e0d4707a38329c1cae0d771bda82bdc16520e6d05f1838f4157a1fbd054582374122a37a0ab90c25241852251d059e8267c14fa0b130be8835542f263149055b85e7c1a8e0d9506ec85f9c13096521876e831c4f2431fbd044e83072d2430e45078f83c641b220b311c24823e2fc4308012a10829141c8a099f078f9c8841882095906688341460720d30b910c252416560aab079583aac16d60e1b0598894c41a61542184009df0413fe0a2b0bd282a8c5f7e40210755823ac67794021840087e6c11760ab905d082632ef8308012a608306c1c360f2b0755831ac16d6093b059d833ec15560c410450820041a920ef30598834c419a20e9107a883a84133e0c8d058985ed41aea17933d0082adc1d6e0a5106a383d1c18f20ca7067385f9c1aee0c570fdc83a1410aa1f95054582ca413c6083d0496553061002094906a483bcc137a5d81062082cac11560f2b065582dac17360b3b073d833ec1ad60b7b0598834c461ca0e9107a883b5414ca2bc70fdf9410415ea4641061487ea41da2099f058985e4c156e0db706a383b1c194e0e5704eb82a5c16523b21073683054196a0bcb075e5190612920b49076e822a42f220dd10fde83c7c100a089d05f1830743f260b0d055b83adc1d720d4707a38346419ce0be71d5a5410612920c8d29c082d242f220dd1078f8201417c61f93055b83adc1a8e0f47040a8339c4799538184a4830a41cd2086933005760611420d49354083a9412aa09a5113385e7c133e0d95058985e4c156e0db706a383b1c194e0ce70bf382a5c76420cb5040a830543f723044b540cfdfc1e560d7b0bfa82524137a4501077d827ec1d560dab0fcd822ec19d60c8d1d5c82cc41a6217b5068c83a4411a20cd105328af1c1852099f079485e4416260f1f0bc982f8c1d6e0db7114683d1c1d8e1f950ff48315c1dae0a97065a88bfc1259450184a4940041a620f6b0475832ac1d560d3b045d832341aea7a01061482cf4181266018fde85fb41d397a0186a4835f41e520edd0fde839f41c7a0d5511338267c16261793055b8351c194e17e704cb8395c16521fd10fca8c1faa003094906a483d4411a20cd106148267c1e520b130bc982adc1b6e0d4707638329c19ce17e704cb8395c1aee0a97059487e54130a0e851e7f87ee245ff0915061e4f3fe1afa0ef305328ec84196a0915054582af440fd3f7f84a4835f416d60b9b067d8eae416620d31068c83a441ea208d10668830a4133e1791075482c4c1e3e1fbd0bc982f8c1c7a0ab711468351c3f2a17e704cb8395c60ff0985103fc39b418460e0c97dfc310416560f2b049d82cec19f6088706c6839f416e61fed06ba4e6fe10020c1b070d83cac1d560b9b059d82aac1572258304c64cafe100217a50551836341b820eb8925fc2524174a0e890bd8821c4185217dd14754dcfe1e2a3baa939fc252416620d3104c88a46a467f097d05798cf7c413e0a4507228f0fc3f460c6306858267c60fa263f991c8fe2440520ed1063a8bfe2787f3fdf11778347c13f60ced06d583afc19d63cbc9fefc2004655e37df99678310415563e5f1c1e4cf7e2f460a7f1aef833b4177d35df98af8a01c65be3edf060d89b7c473d3edf92af8fd7c1b0e26df863a83cac16760d8c996fc25f419f60efb079583aac165608bb146fcbad41b1a20df843a8380a7ebf080112af8361c1f0e0f2b075582e6c12760b3b05558997c1881255f84a482bcc6ae23da498afc7fec40ca3e5f87558a2e25cbf094917b082bca4cbf080104a4825f415e60d8d04c687fd417420ab9045c83b5417060a7d073e8380c3ff620650755835d41f0e2f6091cfc200412fa0c1b070d83cac1d560b9b059d82aac3ff6) (ReplayFast.packedGroup 6 0x6ae90450828041002213139d498ea483d20e7d057d827ec19560dab069d825ec19d630f10598834c49d620ea12478507a6180208dd076e821fc12ba3c310519889ac1a8226453fe888292d5d3080104a4923a461ca0c41073a9b9c4a9d23a390614915c4183554e9857d827ec19560dab04bd833acd2e148e984008300410fe095d1e18828cc13e22645043b825dc1a8e0dc718728329c114e0c411d9082d045d920848b1b4c2004129259a925d4969a461ca0c4105c882cc416d60ceb0795836ac183609fb28b4ce8e418516169840082a8c16e6325d044383a1c1e560dab0595832ec657e0c40ad34c2004707a0c4104a49e1a418522f39060d839f41e560b6b073d83dec166251310bee5e1a6100209491d1c833ec1df609fb079583aac1b56099b056d87e6c19d60b3106988330414d20ed104348baba975363a939d4c23445c720d30b1d4c200412920c29050d8902419560ea1065082dec1b3945a99a1e8f184dd2159a984a482d24e6526ea906ee839f413f60dab06758c3c2dd53080104a48e0f4188221313e54839f41dba0ea9059883dac19560d3b06ba93fc2f9530949057d83bec13f60cab0755836ac15360cdb0fcd9008419d60b311d5c82aa411521791071c827146ef14f29840082a8c16e6325d055c83a1c17420dab065d82632e6530801050082d04905217bf3c9485ffc15460b73192e83a1c42c232bebc94c300412920a6504c88bce416620e7d07b5833ac1dba09a90655836ac10fe1fab04ad823ec1c0e0a3b04ae8b4242faa3c3111358227c162a0d4104308205413e20e4505f18d594725a24d10424520a61bba2f39073e540a63ffe0a2b06aa823541daa17ff23c4829141c8a0d9f044f9c8847cce7949216485e4416620b6b07b5823ac19d60f2b065583aac1b560d5b075d8241c12b60bbb0703822ec13f67ac9078c82be416c60c7506ee832343f7a0ccd059683932f59308010fff831048fe20cd104ac8204c1e0942c98400825243ffe474906208334412b20d31120482dac11d60ceb061483cac1d560dab06ad85eec120e08bb04fd83c1410264a093df851d2610021fff050083c641b220b3107b5832ac1dd6095b066d825ec1c0e0af905b182534dd225708bca4c20041292464906209adc41b220f2b05988306c1af608eb075585fac1d1217b137b85192612921fff066882564bf625e910698890241e560f6b0475833ac18520d5b0483832ac1d560dab0bc883c14177617eb0fcd827ec10260e89059c9c7c419520979076683cb43f794789abf882534dd12658936c482524bf620f2b060d830a411a25e90b6c4c2004bd1240f107959adc2cb130ddd38c49fa2418a217b1110e83a22e3130801050097ec41e564f70bf44c2004bd1337f506205ba2610020a653a848280418ea748906ee83144efe20f2b075d835ec61e20f6b34f8832ac1c9a0bbb06665d2263ffe5b0905c882cc416d60f6b0795832ac1d760eeb066d82eec1c0e570907b182b341a5a0e4cab84c31e41e322039076282dc2b6130949066e9ba441cf6097b0795832ac18360afb061482cf43f797509a1049b8241e560b6b073d8c8e4dd220d9f043f82c4c12ba315905198fbbc19e56e0984008252416560c1b06bd83104185217f506048367294130df5045e83234556a1fbca104c20041bba77f1079582cac188260090fc88c3c41ed60cab077582c6c1b520cc507b8580263f6a081d04bd832ac1e764ff18bfa83232efe30b6b187855fc62f7e0ced387851fc61af669f0bdf8c200412926df1079582cac18360c41061482b44117a2088b6f8c252418d60b6b1e78834c4155609d107558c292d3e30ef5049e82a72e3e337f525789adc41e560c1b139f83dac11d60ceb065583aac1b5608fb0bf5827ec497d4af1840083104bf620ad106fa83cac1a623c0507b5823ac19560eab069d825ec117640712478c35d4191970f1ad9890dc4ab42087ea078c252418360d7b37b8d6dc418514f71840082cac1af60c410ff885fd41b395b718bf88beaad6e3080105b5837ac166208c1074450dc6100267b10500839d4191a0ef53738925c48ae30f2b05b5839ecd2e351310598525c63ffe0c1b04cd8296c1af6090704099e9c2dce30991076e831c416620c1d123083daaf4e309490fff830a4167a099d0434828241a620f6b0475832ac1d56095b04bd8381c3f3651311cc182d8c16720af9056c82ee44a394071876e87ec414395fb1840082dac1bd60d31065082a22cf63080104a499ac41e560b6b073d834c416624eb134d8830a414360e1b065583aac16f60aab062085fd419420d9cb4d8c200412920e690468821a4133a0c4105bd832ac11554eb184a483aa411520a1cb358c200412921fff05958306c14b60d5b06bd8241c188217f506ce82a74194209a1060482ef4127a0d3106148204c1ed608eb0782832ac1d5617b9054d8256c12f60e070fcd8287416c60a71147c56cc610020b3b079d822ec1e560cab075582cac1af6097b047582194578e087f069882cc4a2620c41065083a841b3951318400839d411820e1cbf18c8cfcd1a256d0b718c3b54ac614e3186798bdac11e5563186aa823546ae22da906c383e1c1e560eab059d87fecbba14231859582aac1e560eab067d9d0c61f0e0e7d172f829f288630d87077d9a0c2b0630f873418c39f414fa09490579834f4167a22b0bfe8c31dc1e8e0cd6b7e8c2cac17560f2b0bd582e6c167608072ee856f4612fa0f3b055d832ac2f560d3b062d880141ae95dd184be8a01c7b0e0ab904c69974617860e02a2e8c200419f60efb079583aac16560bfb0fcd822ec500e0d8d201083ae41b820c40ab68c2004655e74d118bb88bbc19f60efb04fd83cac1d560dab0595822ec19d639e706205d3466fbe0800aa68cd77c62ee22ef067d8cad465bd68d184be82bcc2f461fa304318318c14c60d0b04a7836bc15be0e7f07be83bf41016569131a8829141c8a263f04cf58d4610024e912ca8833ec1e560b2b060d8310412923e89272888ee2b2a309493bc89c14413fe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4906be9b314d84a0d4906be83bcc44362dab055b83adc136e0d4707a38331c17ae0af7053b8340c18660f730bd982a2c142a7ac51ae6832d28a4b0d7d04f182b8c6d5a762527628340c2f2a17b30beb8d5941e8e09f738125d8961de60ea30fd98886c156e0db706a383b1c1aee0ef7054b82a2c2f2a7025065a5b0961b460d03256282f5c142a0d47065a833dc172a7ac505945c0961a921fd5060a85f2c157a0b28afe2c200416560d5b0620825641a0967c584be8aaacc78a73c507019bd14133173c584008f60c12f963c584008dc941932339caee2c244c1cd96dc58ffd8a01c555575c586a485f5c3fae0f4706638359c1a2e0ea70fec82ca416120aa4a0e2c7f1411e23dccaf62c2c2411896ec5868c87fe29d8b0d7d077982b8c13c62578a362c5ecc2f957ac584f187f4c107a0d4aa562cdab4563972c5855e83ba2a58b0d7d07798340c563a22790feb5b3161e2e0a9706a383b1c17ae0db735a25e3161afa094704e38351c1b8e0ab7061b8340c1b460ae30fc95bd161002097d042d832ec15720eb905e1837041d196b4586be8886c1b460d02a9a2c25f415e679850fe5834ace28a0c0305018314c141617af047e827f42ffe17a537f45c51612fa0af3272287ff410060d0b075791e429c8b484522228cc74d48a0caf06779174445dd6a458400825f4f88a09cf068082bf4ca317c4584008252412fa3fdf048083d24900a0c6ea222c5e94157e0c6f050f95b42908b5f850bd2823fc157e0c6f050f8d77abf0b080104be9ae141d6a09b5041f82afc191a0aa3120a5ae16a70a0caf067795342a70b08013ac29b614139e0d01328c5b6166bbe2bd506375d61612fa0afd16b2831bc6bbd7985840082524e0720b8107c083cc411620cb1055883ac417920bf7061782abc1d5e09af0bd787ebc1202088107a482b24dc62097d057999014ba0a08af31829541416fa0ca31ec39bce410ea0d8d079583aac7b360abb04cd82fec1b0e0bdb061d83bec2f560e7d062d827741d720ab91e5e8b38c11156305875285e948c720c6eae82cd0f419ba1fb519c082beaaa0b45051d4a8a01a8a0b097d290282cec11760abb079583aac2f56096b0bed82fec1b0e08eb077d8316c1c060e7d053e82ae484720d5906e8834c2a40b097d06c682634980a0f2b05fd8bd9a980b0b6b067d888341661640584be82cbccdf20c6f0bd29201615462f2b24fc8e12c1cfa0a7d21fc82cec19760abb2de883cac1b5617ab05fd8361c1d0e0c5b07019a7e47ca143f984be83634131a0d75049d834ec1e560cab05fd85e6c1c0669f985e182ae293f3097d379c83aac1df60e7d2d9c82dcc1d0e0dab042d832ec4b0d66f984be82994d172627904aa82d54aef20ca3053a8f66c1b1a0b31069882cec1e760abb0795832ac2f560a5b05358256c12f60c5b05288387411320c8307bc822e4180a17b8abbcdb5e4cef30e7d053e82b74faf20f2b059d9cde612fa0af31ced834f47c957d7985798361c71816d7984be833ec15f60efb04fd83cac19560eab06d5825ac1ab60bfb053587e6c11760ceb14038380c493e0b310698826341ba20a5105e182b0c120a0e79045c589e612fa52b9283c839f419f60efb04fd83cac1d560dab04b582fec3f3608bb06758921aa0f30af3056e91ee4500e0bfb0ffd83cac1d560cfb07c38a0328f73097d05799c6e41c0669b90795825ac1b0e088b069e829f41df609fb0755836ac3f3608bb067589cec1a6169b985cd82cecbba171b9857982fec3ff60f2b0755831ac16d60b9b0fed833ec1f0e0b31075c829f411160a5106bc8c4c2a5730ca3053a9bce47b360d8d075582cc415760e6b052885eac11320c5b075c5a2e6115e095d231c924e419463d87079582b6cae716f3984be87e6c11762586ab9cd84e4148a56390be75ece671820af2ad9cc25f415e6098306c5836342fba0f3b0655823eaba730cfb057d83bec1e560cab075582fec1a7608bb14039a862927341390be782914c2730ced19e3504e612fa6e39331c8380adc7317fb065583b6cac732a293d1c598e616465a38a31cc2694f47356990fe7568e619da55a1052285f3c1ab20bf5186d508e615e622b504fa83cf4117630db044583aac1ab20f5907c5830ec132a17d4b81cc200412fa5bd9075a826d4107e0e3f079f9df66191a0b3b07958361c6ae22130adecc200412fa4a19050c838641232080f05e7825bc19de0aef04f7837bc3fde081f06808320415fa0bfd328c829ccc6320ea5076a8255416aa09a505d28369414de5699047798664c8b26a59067d82bec1df609fb0795832ac1d560dab04b5827ac18360d5b075d85eec1af60f0706c3829ac1dd6095b04bd8381c148e1f9b06758293411720b3106989256412920af30fff82d241dba08a90bc882424123a08e305868212c11160d3d05ce82d2c4bc23934a4acc252415e61fff0614825c414a20e69043483de416c609f3056e836cc123a0b0d05ce5a9663ffe0e7d053e82b74541a0f2b05b58396c140e0b31118682d8c1ef16459a82c839f414fa0add15068374c1e560d06a82cc252415e61fff067d82bec13f60f2b0655836ac12d609eb06ad83aec2f760d7b048383c1c14d6095b0583833ac149a0dd3398c82cc41a6209f307bc829441692090915eb8204c726961999a1e9fc6415f63e8506558b994160e7318ab4cc30041a92095d0519827c478620cf3043b831dc12ee0d4707a38371c194e0b57070b8335c114e3b21042482c241e120b2906f683504182a3eb9058e5fc66687a0cdd0fda82bec13f60cab06d583bac12f60ceb048e8c3c412e1731985798262c1ba56319907c82e6c3f360f2b07558306c1b0e0efb1f9759466143e0a2b0bd282a8c5e5620f905cd85e6c3f360c5b0795832ac1d5617ab060d8361c1a760efb055d8957cd4330d7506c6528668432085305bf82bfc7fbd421984be82bccfc620c5305298394c12a60a0b07058333c10de0bdf07bf83bfc11fa09fd06f987fcca0524fe8b7f4d3ca4c2d14fe9840098da41d4a09a50bd287e7c2ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ad521aa54c363f6a0ef5064650c36b5ea7af4be86c3cfcf4195d0d84f18aee41d254d0d85458278c1d25550d8fef82bcc91aa0cfb07959043413e65a0d059e8dcc2c21b0d6d316a5043615e60d8713a58e072dc1b0b1b04ad836a415f20bb1068c82892f41b08ed3eea5683615ba08d31a98821f2e41b0ad30701548361a1e2736b106d6bd4ddaa700d220683aacf0194c0d86aa823541daa4694b206d80341291440d870d8e8c2f01b17a523ca5603616ce615507b3520361efe56d0b806c221c5c620a86b006c2dac19d60f2b06d58306c13f677f5873e8bfd414f967f5866082a8418817bf5bf7a834c41ea275f528fa8257c64720a9ea1fac251cf18a0d47070982adc2f2575f5869882cc41ea20e9128fa82a7cab2a091f05f18cab2a3eb0b1307428fe142f257ef585b5833ac1e560dab04fd88432adeb097d0ffe92bd28deb0cfb246a5ebd6d8ca7cd4ad7ac2fec7eca1ffaa57ac25f415e61fff0bfe8200c2f461fa304318318c14c6094f06d782fbc15be0d3f073f833fc15fe5135061c903d61a920c4529a28388caf22529506d183a8c1a560a6505eb85f5c3fae083706a383d1c198e0ec706f38285c10ce0d670ff3827dc1d4e0ee707bb8305c764248751c1e884c4677a098d05b583dac11d60f2b065583aac12b6547505aa826942f3e4c751ab282e541b2a0b2904cf83ca44a394c75bc3a820541e3d547584008c1bc80420c40bc3ac20044a3617f50620521d61a920ef306aa823541daa306f1cdf9f2d43faa4db5078f87ee4e26a0a15060a8267c15160b29068983a144ab234ab067491b1410714db584a4835241de60e15048a82ca415161fa90614939441b7e0be3275a8267c1a260ced158e53ad610022267062082cac11560f2b065582dac16b60d311b9f83d44d14a179ebe5ac20046aca55353f9a8267c10f22267062082cac1e560b6b05cd82cc41d720e91068c827e2fe6b080104a4835243f2a2a75059483ca418525d35062082cac1e560b6b05cd82cc41d720e913762574d6804208d10755823ac1a61553586a483bcc1e3e713504cf821541b2a6494b89adc8847ccd51358400825f415e61fff06c283cd4886a1ffd040187e8c10c60a63068582c2c19fe0a4507228267c1e3e722134909565418820b6b066883cacbf894435a41a830641ade0f6f2b68520d6edaa5fd5057983c2c19de083f2b6857f5612920af321ea825941aca0f6507378217c199217f318f39bf441daa37db1b7350f56ebaa7dd58400825f41d6a09b53bec5d756b2aa69d506aa823541daa30eb2b185a7561002097d2b68828641c325bd9071197b5611726ed585cd8b8c43f3576d58fff85fbc1dbe0b3f2b685eb5612fa315f0fda8b994191a0b033b2a58b5618360d87114f5f3561002097d2faa903541b1a098d075582fd42fea0aab0ffd8a27a91ab0e7d053e82b741dba44a4a06ac386c1df65830afaac2cecc72a08baa7aac39f414fa0f3d22aa59d5615563e0121185ed561002435506c682fec1cea0f2b16f38310286ab080104be83634131a0e75053a831043fea0e02a2aac22f44de17955a33283002b2ab0b6f069f83114ada17155843b829dcc2ab0d470663835dc136e5664b72ac25242f926f14bb2ac3d0c1c05565585cd87e6c1e560eab060d8361c1df6255eb92ac2cac15560f2b0755833ec1c360f8712af531561a920ef30fea830d42f2a0b95054582ca413c66ba4b82ac2dac19d60f2b06d58306c1b0e6564b7cac278419c20c40bbcac2cc461e20b911cfc51e5612fa2207127c915941ae60ab906c19da92c72b0f2b07558306c88615d9585f18ac741bf2204d043c5565610020b31069883644540d5995843b829dc1a8e0cc706538325c7cc9419595928251c118e09c706a38331c1b8e0ab713c251a5616d60ceb0795836ac1b0e0a3b10d454a567e620d7cb14ac3004146609f10424837b410c20b1d061083502c92b1f95046282a2c165208f13d32522561002094905958306c55d540958679823cc104636f0b78ac20041292098106c0824441a220f110fe48323c149e7315870093452a62b0b6b067583cac1b560d8704fd8dc529a2b6fe5052e91454188a7e14a28ac33743f6a0ccd06dd82eec1e560cab05fd83cec480d7e15b0f28d5c41c624e1584be87ffc16d60f6b0475833ac7b360f2b065583aac1b560a7505fd82a6c12b60e070fcd822ec13f60e031403826341cfa0bc3056e82ae411720b6305aa836945d560998b7f2c363c12ba5be4bbf2c361c1f0e0f2b075587fecd3715be586be97b941b460ea3068182f5c1a8e08d70622987946ae2085d0498833ac7b360dab0bda827ec146609f12072839f2c3cb0d87079582dac1c615ee5bfb2833b412fa0e8f0622824c416d608eb079583aac17f608bb042e8e76c41be3d9abe72c25f4188a093105b5823ac7b360f2b0755821d417f61f9b045d8380c500e69f904c65039611ba0f1cbfb2c5fa4188a17e13db283e3c16be090d047694d92f6cb090d04768b1ac1cca0b0f29b2c2174a68963658400825f4500e3645075c8a48c15717565847695b42aacb08c105985959613f6255ea2b2c7fec150e6e64acb2c329c1d4e0da706a38331c1b8e0ab70feb823dc6e696e65910382dca9ccb0b6d2a685d99615c22dccab32cf7ac1de56665aa32825228ccb0821062c5e996142a1fd304125a9962f2a0cb5060a82ca4161268a507c482bc4fb496c6584be83c8c12460e02aa32c221cb0ca0f2b06f28ab62b0cb0a87283283aac17d22df0a832c2524110e0a87079583aac18360c3b15b08a282af4b0c0106a082d4412c22aed07165ae9618020e51041e85ea41a422a78a1d2c3acc1ae57da58600835243fae0c3706638371c1d4e09c706a082f44165169a58400825f418321ff706e7835bc1ede0eef05f78307ccd4976a586e18380aad4b0b09077459a9656c20c1b070d8246c1e560eab06d582e6c16760aab0ffd8a01c1d720ab939e28380cde8a339ca252c2524914a0af2ac52cc60410f968a585849cb12914b0d3d059e88742a14b) (ReplayFast.packedGroup 6 0x300706c683b54117638611a1e5ecf61cbe533d04d282e7c19da74cca99ecc1bcdfa252b93daa8b2d4718d6d3d84be82bccffba0c0305018314c14a60e5305058382c1e9e17af047e827f41be61ff3052e85f8411da503d0622968f4c81a33bcad1ec200412920d55046a83b5460de39bf3c1e830a4ba6a0c41059583cac16d669b106985e0f6d07a0f2b33585a0f616d60e7b275882cc2a07b1fb537488d1841b197fdda5ee835741f1e0aaf0577830fc1cfe47dd852e97734fa5a08ed2e9652f761002094938ae82e041f0208b107588272417920bf7061783abc1202088107a482b2414ba4c1d05979f3742fc208ed06229b8c419da5d5d07a89fd74c5ba17cf058982e4ca58a0be3042a886d2c5bb0a7539ae99de2f9bb0af306c2829142f9e08ed0bf09b8c4baba7f5d053a9cd741cfa0a7d056e9cde41a7a3960bfaec2bcc1b1a0b3b079d822ec1e560cab07558361c12f60efb1c0683072e6bb0efb36bc83aac12aa0a051dde5757612fa0d3105b5823ac7b360f2b0755829d417f608bb1ced8380ae2bb080104a49697413020d810488834441e221fc905278380414ba0c4538ce5697615e6425d068582974a4bb08ed0bf095bd284bb0c450fce9d17419de083f3bce5d1761002097d27ce9de7414320e190bf0822e417361f9b079583aac1b0e35710476910329f3b17e13d065de762fc2494cabced3a741b0a0949052e98e74873a09c9047694e762fc25344b1cec5f84a419439daece83d3cbd395d9d840082524bd3a098106c0824441a220f110fe48293c1c02719d847685f841262471d371893852bd3b08ed374ec5f84e0714e9da28e85e7411da0af3254e98a7416160eaf284e52a761e9e17e1294ec2994dca9629daf8e952741c5e085f079f934742fc25d1caa4ec2524f13a0dc9300e5e276e13a409d0bf09be34bb99709d8737942762fc20c45381c5027615e6090b300e57c76195e0cef041f835fcac3a22eeb38ec3d0412e1471d866e87ed4199a0dbb05dd83cac19560d87057d8d5c468795d1d84009547412f94d1d859d8b0e455c1551d875a826d41919451d84a482bccc43a0b5d07ae82e3c195e0cef041f831fc1afe0a5d047687ef4ac3b0cfb077d83cac1d560b2b05fd822ec62ee7d2d21aa5887611da0af32c0e8242c1e9e501ca60ec33743f6a5d05060e8d5c462c20e7aac0ec2524ffda09c906e49407614ba601d862285f84f3097fed853298cb4efda1f9d2df65dfb61c220df7058783e3c832a61acadf6daeb4d6da51ed2af69b7b4f3da0aef05af830fcbdd96ded840783c3c151e5eecaaf6c2f3c145e0d2f2f765e7b6e3da419507328297cbdd971ed84b790652a3db094f06d782b7c1cfe4194af76c3524ba5a5aed0714824a4985a5bcd361683cbab5db0c0106a4835f4eeda40ed044882a441a520e41261696f34131e0ced19758886ce2aa3179075b833cc10860f47074b833d281db4c2d2de69065412be5b6d15925ddb6189e2b25261696f34137e5b6d867690fd2d6db69ad2dd6956b4e2da0c4f061f839fcba5a4c2d2de6826fc19da486d240682114170a0b1f1d0083a7ae2db416d04a782b7cc359416d86a4974b4b15a5a6d069499a341b724c2d2de69deb4131d5a6d86a483bccc35a08e5067282b94985a5bcd04af833b490da446d3dfa93034ebe9446d842282e14123e3a01054f521b616ce0f6704738351c198e0ec705eb826dc1cee4e30bbd6c33b4b01a35eb38aa9e2b461215badb1d683522d75b0d4907b09a6b4fb5a63ad8714824a4bd597dadaad6916b4129e0adf073f986b2ab5b0f0f05af966b28b5b5d2d2c5690cb2b35b0e6530d65a6b6101e0bcf04b782bbcc35b668d184892ab41b715ead9aa499a34124e08a71848836e41a8e0dc705eb825dcf1594aad86009da34f15a087704bb8351c1b8e094706538229c76420e4938e682922f15b409506be562b61002097d075a826d4176a0a8f06978297c187e39911ab88361c170e2b110795832ac186a0e35073d82decb32a3010b196c5f849a59432db7ca82002fa5b76650400574b615563e5f33aa534b610ba692d07c782bbc16be0c3f073f97732d25b097d057993734f45a08030fd18218c18c60a6305858293c129e0daf056f903d2f45b080104a49f0b413020911068883c442f927314be16dbe34188a5344b616c33b44bd54c2d8400825f4911a6c8d10e783bd4127a530d06468263414ea0e7507018350c78f20c410568834c41d5a0dd50bdd8c6049ea95bcdb82a9b73410560c2b06aa823541daa0dd53bca57736188a7564b6e6cc57c96194dcd8400825f41d6a09b504478217c1c7e399106ea94d12e39b09611e4854736180208590721824dc1a6e0cc707638295c122e0a2d051082892f59b0c01055b83adc136e0d4707a38331c128e0e370bcb835047bda0e42ba66d1494a14954cd8779826f4185a0a2d0725830f2d19b0d49065387e9c16520b952b525033618020ef304a38395c1aee0d41054583034bb89474d87798251c118e0d47066382adc1eee4d0cb1a6c200418020e9106c88310411420d41057883dd47bda0f20bca6c22d4477a3b20b4a6de5541449494d852e9d592e29b0eed10e35453611e230c907c45053618020d4905eb87f5c186e0d4706638371c124e0ea704e3829241c9208f105788d642c49b0d7d06268213416ea2c08b626d4c5415e54c4d9ed582dcae89b097d0579832cc1d66088b07a98380ad09b0af3073e8a94414f9504d85d182a4c11260c9304d18ac72df1b0c45139b53e361002097d06aa823546ae22da917ac8361c1f0e0847079583aac1b560c9b059d87fecdb8a6365140383ae4157267c50bde986341b820e9932e882a32c31b080104be8310413320ba105c182a32ed1b1fd715e88bca2cd1b0b6707b38239c1a8e0cc7076382f5c1aee09b7073b88c84748a0992b646c2cec11760f2b075583becc219448d8400825f41c326ed51ebc5223617f61ffb079583aac19f60e1b07c388a7ade1b097d18af9c95465be0e7d053e8d8d41e560b3b146f52c3655c2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b1384769fbd4ea2646f507958306c17f655a3075582a1cbc857513b9099be8c12fa0af32b09829f41cfa0f4b056e8a83411160f2b07c38221c1d560b730ffd8f6aaac27097d067d83bec1e560eab05fd82a1c989972138400825f415a65fe3056e839f415f60efb065583aac1dd6097b052382a1c16e60f0305818247487c6337910789d28abfc70af3246a832cc583177e384298233c103e08bf057f9f6f2b7c708ed062285f84891973e3871198f8aa7c762e31af858f8e11da77a2a1f1c2b7467097de3847693e8abbc70c0106a483bcc7602504d05eb85f5c3fae23bd06a383d1c198e092705d383c5c10ae086707bb94b8c15160a151ab282e5498aa0b2906a0823c41e120f88a971da9941a9162e384e39128c1b8e4142ae71c30041c56092b1700835dc16ee0d4707a38215c15ae0ab704ab8375c1e6e476304068384c689a0f8d05e683dd48ac60d40a3b1c35f41a064ec505ba97e8c1b25736385e69158aa6c70d49077985f6414460b61043982f4415160b29068a945328ac70c0106a483bcc137a566305368398419d20a2304e583af2bcc70c0105168dfb41c420e42ab31c2034d9456663872b9480c12ad7a6384a482bcc12ca0d650687839bcb84642638bd283114491235c71b63896e43fb55463ae9c90fe474c24f22bc31c33ec1df60f2b075582fec1b0e0a8731418881cc2855fa39a8e83e32df4708d33d2153e8eee46430cbbd1d2a8cb7460c1906e783dbcfb795ba3b2d182ad4125e0b6f051f9e68ac7470bd70feb8351c198e0ab707bb8b804443555a3877d9d0c2cb47090d062294e72f3470c4529919ba0c16560aab05d583cac1d5617ab067d83e1c100e2207279155a8e131a0d8d06b982dcc13860983154e52a8e1002094904c08360412220d110fe49b20ad9470e1306365328e865a4354ba51c3d54dc86556504b85128e5f0a714cbc51c2cac15560bab079583aac2f560cfb044383e1c100e6c652791dfc0c16e57723a19682cac15560f2b0755833ec1c365830a591d048ca2857323907e83c7aa647088712dc9c0328647080132069e48c4d726ed5069882cc4157267f5075c5e48e12920b2b055583cac1d560cfb070d9dfd282470e5d292e5f88e2fd20c5d04a48243416da4af5219682cac15560f2b0755836ec19f60e1b1a87945a28447790306375f08e1eda7822ae11c7ffcda856c23bc8182afa98471fff060c85fbcf2060a1ea211c31141e717823840082524121a5bc30488834441e2217c90fe487fdc1e9e7b831d4a9b134d8ca6d83066a824c2b7870949057999d0cae8617a505519570c12ca0d6504ef85f84188a36c6aae1c200412fa0af337a18314c1ca60953070585ebc11fa09fd1706916a464ba0887064382a1c1d0e09870795832ac1d560dab0bd582cac1dd60a9b066d83bec1976081b3e96839f471ea0d8d04c68377418ea0c4106b882e849e520cb907aa83e145a1d6f43b7c1832bcca8622eeaba1d8d0cb685674386b783bbc183e4382ada1c7ffc1bfe0baf076f825fcef056343a4a19c50cf20617df3f215b50e1ade0edf3c8185f7aaa870dff23215950e19f60f2b059582fecfa5a3a34a4a1de40c11fd7143bc8185ffaa287790304ff5850e616a0af2a0a1c30dc76017e43861c9890abc876c6506b95b90ece3a0800a721c30041c420c58ab21c3aac3ff66c64a321d740c17fd7a4384be82bcc1d6620caa521c355411aa7d0327c65890ebf061fcb05159310c16da4382a621c200412921fff3dc182db4bc0608b10758824bc155e09af05d7831bc983a69fcafc1c3db4df0767832ec19de0e87067b832f0159e0e3ffe6b8305d75ee0e3ffe5c8305a75ae0e87065d833c819720c18de5e02a1c1c7fdc1b9e5e02aec1c5f8457a96d8384be8ea5483060b7306b983acce89a0e0306c3821d419060f2b06dd82b3283070af304438c254150d6e83862289ae4c419768386c383e1c1e560eab044387fecc506220721d25ca0e17c60815187658a0e12fa1ffb390691592b907790307675b20e188a093105b5823ac19d60f2b0755836ac17f60d8705439159413f622073f81da1341ae55f0386e7835bc1ede0eef05f78307c10ba7dbd056a8ad84c6060e1b190e9f4b2c60709d534d250c0e2fd27902be81cbd64fa595d038fff9e40c169e0baf0bf782cfc9405450386229de72f2070d2b270182ad4191e092f05b78317c1a7e0cbf25015780ee4aa7d2d3dde5380ee40617a30727826bc1bde0cdf049f83bfc9407085d3ede5c80e121a5c02a901c351c1e8e0ab705bb8dcd2b8075dbd042e82bcc18726803068582c2c149e0eaf292e5a00eeffa0e65068783c3c145e0b5f06ef8357c2fc25c7d37c65dff6d7fa0f8f055782bbc187e0f7f3ede5aff61002097d34fe828641c3217f704e7833bc3fde17e1047683114dd3a6319071183b54bda969fd84769fbf4161e0c2f052f82f7cfb797efdb9de82524a2fa0d85059a828d41a6a0e45052285f8485fa09c905fb87ebcc9fa08aea17ed73f4111e467cae7ed7df410a60f4f0667821fcc9fb798506d194a5417ae0d4704ae8914414ce0a170519827c4d2995f7d840082524fb7a0911068882c441c020e0f0607838c416d60f6b047583cac19560eab06ad82fec12b608bb1403925f412aa0b550702828e416f1497dbe729bce487f1517d862285f84ef7a567d3d3e8214c119e1faf3ede559f6111e0e2f233ec20fcfa197a7d84a4949f4139208af2e3e9e612a4fb4fbd07a7821fc94325c7da94a82f5c3fae0837061b8351c198e0ec706e38249c11ae0ea707ab8271c14ca095d1d9098a5448a14fbda94e9f6f2ef7b0e1105fb82a3c199e7dbcbdded399462be0dd514039bc32e77b0f3106fb834bc10de7dbd8bf097732bb7b0bed24de8214c119e1faf040f8377c117e0b7f057f91f72937b0949057995e741c460ea306d194a5417ae17d70feb8351c1e8e0cc7055b87f9c1d4e0ee7369e820a41cca0d0f0787820bc145e0e6f042f82d7c11be09df066485fcc14ba17e10622823b4a26a0a651d909ecf43f6a) (ReplayFast.packedGroup 6 0xa4f075782fbc121a17e92591595ae15e67a6b070583d3c2f5e56ab0515919ac5c1a088707958306c56c24eab3c5595aac145636cca335c5e94ad557a6b84a482bccad567fab05ae83d74171e0caf0bd285fa412fa56ab0515821f419f60efb39f183cac1d560b2b045d82a1c11da432d2b515feaead5617a537d5c5fa41002094936d596eac1c0208c93cd556eaead560a2b04769e28c865a56ab05159f354ac8640d4b6d5c2004129256ab048083d2418ba79aba755823b4ad560aa33c5595aac14560c450bf0927e4efca5462a755d5aac14567c22ab55da2ac3ffe62ab06ff82ebc2fde0edf059f833fca95562abb25585f7c2ffe0c6f04ff82afc143e54ab8bf49280ac9574303060c97c0af1570bed0fce9c2aad1571ff70bf49ee0ae157632b051583b541baa0bd526119032cb84643cb0fff9ecaca2860cfebd95d4cac8446494338a19b08c9485532b8fff9550ac657094905799c4ac12ca0d650687820bc1cde085f046f8277c925617e92131524ae2fd25c22b895c252415e61fff321582d741eba0b8f0657833bc1dde083f063f825fc1afe17e924a1821f419f60efb079583aac16560bfb045d9b19411da4ca2b215c7ffc9b960cd5056a97f2c1bfe0b4f05d785fbc167e0cff3ede57f2e979677cb0bd2827faef9717a5063785e942ffe4c23206582afcef394bcb85399308c8196790321e5c373c1ede0bef060f9f6f29b9717e9040087ffced960b8107c08373c1d5e0baf0bd79088c11da7863073e829f415ba76833d9c5db2e12fa1fff3bf19132c18060a0307a78307c1bfe714317068221c150e0f2b075582cac11da26b9062291032899758cb0bfb96f8ab1971fff23a59032cfe960b3f067f9140a81971ff73dc15fd2eee9651433dc19b08cfb79774b8ffb83dbc17de7dbca3a5c25f415e61fff05399c24c3ffa17a30fd18218c18c60a6305278253c1b5e0bef056f834fc1cfe0cff07be9f88c1b7e0c39296983614166a0f35041a828d41a6a0d450722829141e3e099f292e83bb4b0960e23399189ae486460b2b0455830c410620f2b06558396c16b63188ac25d50cc1802760b05eb85f5c3fae0837061b905341a8e0f47066383b1c1b8e0827049382e9c14ce0a1706cb8215c15ae0ab705db833dc3f8e086704fb83a9c1eee0c1704e39122c14820f75057883e341f12080d374582b8cb4656e8bb64583c4c48ca4ec50512820949c8608c504529d7142f960f290bd4838f44a3a08dd2c525b22e1d260bad1bf6828b49c860a24a245c30041a920ef306a082284181a0f8d05ba83164a61608f106c482ca4fb4a0ee905b082af4151609e33e8583a4c149657a4a985c3e242f8a0f0904625f42e1a920d4b185582374107a0d8905949f6943f520ee9071e821f419f60afb1ff983cac19560e55128e92254dc19760b8600835f41de666b321b99ffcc1a82094704638351c198e082706cb8215c156e0cf707bb83a4c4e3a0a8b07098340c16ea0f8d1f8e82eb4107a0b5105165ffce1a920d7d077983034c3e60e1304898340c16ea0f8d06cb82e5c1a8e0f47065387e9c1aee0c27062b83b5c15ee0a8b1f8e820f416a254cd0594821b43f5a0d090774587ce1afa0ef3074982adc1d6e09b7160d8351c1e8e0cc70be38329c102e0e5704eb82cdc1aee0e67070b85edc2f2e0f8d05ba8340c18b253b306e685f34bee60c8b0599828943f8a0d8929b182312bee70d49077982a2c7b025d0d28a694d8c16a60b290bcf87ea413660f153332825ca86e70c0106be83bcc1e260ae304f18340c101a7673054591d341aee0b7706a08351c1e8e0d9704ab8375c1e6e736307c65d9ce18027db3312683e34179a4273123282edc1a8e094729d98350284e70c01343983504128e0b4706a383d1c61560957143082af4acc5687386a494ecc1a8e30ab0478836248f660b29055383d1c12ae0dd7079b9158a8f670abd05e8831b41dd20d5707638319aa7670e5704eb82cdc8ac57db38600835241b2e0b9706a383d1c128e0ca70fd38205c1cce0e170bdb8350418b22465051287f1411e208c5059482f44d14966b38600835f414820f75057894ccc1b2e0b970bcb87e5c1a8e0f47066383b1c102e0b3706bb8385c2f6e09b7079383e24ae6624650571820941a0608c5079282034114a28aaab99c35f41de60e93138e8384c15160d0304998c0a2a6670d7d07798f7b41f1a080d068182b8c84660d470fdb835dc1dee5a33075b9eb341e8e093305e38315c1dae0a8b170e83c84122633ed06d685eb41ca268ccad19c3bcc1d26271d05d682a2c126651cca119c215c15ae0a37055b9798c175a0e92aa19c35f4142208111af88251c168e08c705638271c1a8e0f47066383b1c1b8e082705338285c1b2e0857056b82adc176e0cf70433827dc1d4e0f77060b830dcd3a62465078982b8c8e9a0d03062c8fc44615569d386a4835f41de60e93138e8384c15160d0305ba8fc74107a0b2905a895334175a086d0fd682e3417120ee8a969c7e949126525d317183bb4188a794d3ea98388ca09a0ba304d18ec0417ae1fd706a38331c1bce0f1707739778c2f3e09b306b98221c1d0e0f2b06d582cac10b626b9075c9cc8c1a3208152eca5f54e18020d4907798fee4c74659652e719998c44360ab7075b826dc1b6e0d4707a38331c1d8e081706bb83bdc178e17a707338385c18ae0b27054b9ca0c1e3e539305a99414c142a0c15054582ca4157a785306a082f448199785387ba8f7b415e20f892f6283092a0a70c01065a9de4c1a820f751ef682bc41449779386008352414820c0d07c68a30416ea0f89062c90712a7270c0106a4835f4fd260cb5058a90a4c1a820c0d07c68a30416ea0f890681823c41c260b290574823a41cd97e93877983b94142a0a8b04899c0941e66097304438321c1e560cab05958256cc69a0cf8a149c200416824c550bcf826cc12e60887079582cac15b60c41103e8feaa912753e325915c24e1912080104a49dc4c1b0209110688823b4d90577138400825f4d6260eb505da823b4aa19)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2ecca4f5c275456c23ff9079c587ae1002097d247583ad4136a088f07178217c107e0e3f079f95aac2f4a0aa3047695aac1456088d059d822ec19760f2b0755836ac18360d87077d83a1c56c24f22a475dbdac105e08df04ef85fa4ad560a2b3d315bdae3ffe636b06ff82d3c175e097f067f9beac19aa0ad52b55828acfbc5636b8579995ac1a16) (ReplayFast.packedGroup 1 0x15aac18ba080104be95aacc3d60a19070c85fdc139e0e6f0677827bc3fde17a52b5582a8c11da49eb3cf595954884579ebbc5595aac1456)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 65, 73, 87, 97, 153, 181, 193, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h65, h73, h87, h97, h153, h181, h193, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b36 b43 b48 b76 b90 b96 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4e83ffa0ffd03fe0dfe82ff603fc1dfd06fe817f067f704fe00fe87bf41df80dfb0d7e057e80bf439f819fbc09f831fa08fd007e0fbec1ef838ea0c7503be023ae1b7c0875003a87ed02df60fb4037d03da875f06ed7c1768076a0d7d0eda02be836d605b419b50cbe826d025f700be00da879f41cf80cfb0d3e0f5a829f41d680d6bc3568156a027d0e3e015ac18f8396a0cb5025a023ee18b4087d045a802d07cd6007c0f35039a86cd07ef7e0b340fbd03de86ef00cd4177b0e9a069a814d40778326b876f024d4026a1e340e35818d036f4346a0a340235e05bc1c35061a810d020d619bc003504de806f07af7075e0fea81af435781fab055e015e81f5437a8397be0cbc04bd0c5e82f500f5608bc00bd0eea87cf03cf706ea02ea81cf43678167b019e04ea807543a781a7bc0a78327a093d009e0f1ec1c780c7a1a3d051e011ee1c3c0c3d021e820f000f61fdc0fdd0f6a81f703b57f036a0d6a86f7415a817ba02d5873500f7409aa18d408d5c3bb801aa0ddd02ee0faac1ea833ba07550daa05aaf01aa04ee807743db81dbb036e0d6e82b743aa805bb83550155432aa1cdc09558337005543caa0e5404ddf0c6e032a8695411b814aa025587150037418aa04540855c3eb800aa1f9507ca07aec0f280eba1b950dae05aef01ae05ca80e543b283abb06ca02ca866541328032b835707a541d2a06941a9582a500a54392a0c940495f815702254012a1f14195d078ac0e28362a095d058a018ae1d14015d068a81450645609141e5d072e804507857838501854342a0a140215819707054182a04141a5dc1028002a1fe507f203f2c37c817ca03e5052e0ef2f80970679413ca01e41ee583b901b9415ca0ce404e5c31c811ca00e50fb207b2c0ec836ca0b6501b20e2ef062e0eb2835940ac832cb022e00b2879940cc834cb82990099418ca085c046582190017400ca1fa40fa5fe07a40ba50fce83e7076941b4b02d203ce866941348034b86e707a941d4a06a41aa582a900a94394a0ca40b9de04a418a5045281c906c960b2403250e9283490149704920092878941c48344b0512011280e743b381b3be059c199d0e12830902674104b00120fe283f140f88378b82f100f143b8a0dc405c5867102714038a019c1ec5e0ec406c50d6282b1073160cc404c50c62823107a7700620fa283a740d381e8b03a20da286a741538068bf0ea206a2815143288128a01458791039140c8a1a44029dc1488048a1c9d0e220622c0888108a0045064e0fc2f07c203c286e140938170b044e01c2836140b08330b8261006143d0a0e84068586a102a14050a009c0085f0f820f8e83c140e081e3b0d82058280c143a081a0b81c7014140c0a1a040205870101014100a1b1c0005e0ff807f90dfc877e02c7619f8031d04fc807e07be7077c037c86be415f005f3067c027c823e401f03ef3f83de01de436f20b7803790ebcc1af00af2197904bc0e8ee01780d1d0f3c839e019e61a780a790e3c831e011e781470647410f20078091d83ee01ee4023a1bb81e1dc177007721db906dc070ec0c380b7219b90d0e04dcf8287006e43d720eb806b9010ec3838183a041d040e000ee1fec0fed03f686ae02ae61cb80cb9025c862e022e7802e03ce40e721bec1b3982ce00ce43a720d380539c327012720bed009c0f1cc1c7007da1ded06f6031cfc0bd8347219ed051c04f6808e61c380c39021c820e007b7001c0f7687f640fb017b307760eec8176433b013b3c03b03db20ed9036c0376c35b035da1cd9066c026ce18d808d9057680bb003660f5807590dac82d600d67c3ab01ab205590cac0e76c19d809da18ed0d2c052ce025808ed0e2c8316003b61f6c085907b6801607e6781db06db41f3207981b9982e600e643b320d980599c333016da036d04cc0eb6c1ad803321e99074c034cff86a602a640532056c196d04b6c02d839320c990f360736e04980899033681c600c661d180d19028c8646069b7829b0246404da06180219870603064083208180019c3fd01fd207e90df40e36c18d817d20de902f404f4f807a07ba408da0ee8086d0374c00d83f5a0fad03d60dd6e0bac03ad0ed686ba02ba60dac02e90e74833a013a7863a023a401d21f680f6981da06da416d203681d69c1ad00ad2196904b40f34c1cd00b5a1a6901340e34fc18d008d2086900340fd483ea607a81ba905d480ea076a70cd604d6836a40b50335304d400d487aa41d500d53c3550035a1ead07560356c3558155202a90e540556e02ac0ca90e56812a062a608a800a90f9483ca01ca7c3650165203290e940656c0958315a052904560494e012800ad0f96878a038a61a280a29011483cb030a7810a020a40e5a00281b2d87f203f240f921bc80bc9c07903b920b2d019606e4c3a580b920d2d0ce40d64fe0ac8052d0164873203324325b0464006487d241e900e9386d2024b4025a194809498052079241c9206481e2de1a480a490124871203126044808490fc483e202e2701c40716818b41b10331304c40d1687a241d10145be06881a89054480a207224191302440444802240458385b830b010b4105a07081b0982c200c243a120d080509e1908002d0fe683f301f36090801090f048382018270d04050487024379818130204040482f343fe0079bf03f80df882fc407e01be205f1867c027c43b9a01f01ef1c1de01b9a06f10d780178c39e019e204f10c780478f0fb803b886dc416e006e306b802b8865c412e002e3839c019c434e20a7005cd8673071c4139a0c700471f0438003887ec41f600f630dd805d88073407603b6387b303b340d9a1acc0acd80b30733403621eb00ccde04cc0eb10c6682ac0233602b000cd0e58812c07d370c580458802c43e601e9b03a6059886d341a603263fc169802621e3101a60718875361a3002310e18830c010c704180018835343fa00a9b0ca604a683f440fa017a3c02983c9a19d104e800e8c3da01da20e4d03680326e1a4c0a4d0d6882b400b461cd00cd10fa883d401d47c36a016a203510ea80126871360c4c044d0426801307e3707c603c68714410a0371b05c601c687e441f203b1bc1b180b1a099107480348c3318131a018d0d480548e1e8c0e8d034686a303c460a8c028d0e46832301237e07101b11058880c402234011b0e880f86834440a201e1b8644024443c220e10061181c302844361a0b0c0211e1c1004110408800407f860fe007e1018686f8074370686028682f8407c03bc30cf004f08078432183dc3e0ee006e10486804306b861e0c0e0d0306868302b8701700e708338409c031c30470007083d840ec036c3c16c006c21d6106b002b0c32c012c2016105060730e1a600a61013087180318604600861003087e803e87f03d001d0836840418381a05a186680268403421ea00c0dc1d400d421aa105500150c39401942040d04500f90f0406000683c840e40364305900190874841a403feb83fd0148432420920012181fd06fd417ea03f41a21f05100110877d41be80beb0cfa0e10827d403e8184381080208400421fc00fc187bd03bd40dea07c01bc1e0bc003c10d7a82bd00bd61dc01cf506e081700670704e000e087b041d800d830d600560833d405803983f0660026086304118009ea18f5823d003d401821f401f75c1ee80eea0f4103a00dbac16e806ea1d410eba0ca0f00a00f20835d41c800c830d20052080904388018838210001041f0207801b81815d065d412ea0b800381f0ec006c08160402e8330304c000c087a041d000d0386a002a04190208801e758020039d43e020f000675e1a740701053a86c002c0603001d01068081400640704800080878041c000c0301000e008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a511db08370a42d3171d0fff832ac14360cb5045a85f7416f932698b8e8324c133a0d9d04a94d1a61002171d0fff82254192a16e704f38235c15ae09770bd78287c123e0d1f0f8f8327c153e20a892d4c2e2419260bed0ef6886a61192096d04a94baa63cb6175b056d8256c3eb616db04e387c9c3e8e33809a54c2e241662173104d4878a4119120a98649833a47a52097306b98254c1b361ef30f95822d27a533b891c948b0a26a530afd0bbe8277272530c010f8e8852418820adb0b8785b6c11fa1efd0fa38277264530c01164082b8450012c2986008952442920c410f2d85d6c15b6095b0fad85b6c2bb609c70f9387d1c5c0229c9068e827ac17e60cab045a4a726799209e10b874872617120c9305c58366c1192095305368228c612122c99f8885932799315e1045a85fe43e560cab0f7982fcc17161f0b04f582c74489216f90f7c8aa24179e1e4f05f785a34750125498f7085c3a72931f5114a4c7c44119131498f468ce0242930ce10b874f9263e560cab1b24c7bcc17e60b8b0f85827ac44930b1d12248347258930adb1c808c12248930b8905988ae242e6130498f2d85d6c12b61f5b051387c9c76213b8986b085c3a571317a904948232247130b471e048b6263eb608bb12084962618021f3b045d8256c3eb6093b0bad8da261b121ef106204ea2612b61f3a9544c57b413da0b890649879b42cda248984648254c10960c0b042d4822613220a289f84cf42413123a090b0487cec4dc2095b05138ec427a13093b0b9d8256c2db60b2706938ec4262130a93060e8e8427c1309f106c44b8262fa636098f598254a4c1317d306b64e8262f12098906c48582469c13c09860085e24128e0b470fa38256c3eb616db049d822ec15b6098906c482bc43de223f185148582418812df19428822d43f4230b110f8885c445e121f1858a890443e7608bb04ad87d6c2e1e0b4717b848bc618021f1d0b8785fe476e22f7104ad8796c1882207116184bdc63e3a1fbb04e38aec276e30c0104a387d1c12b616db049d87eec15b60d8905ec8c5c617820c4090b8c89c4128e0b4704ad87d6c117624111cd885c3a44e31f1d1b5885c3c2ff239b104ad87cec4b622071869d82cec3eb60cdb05e3829ec576308230fe18bac417b2093d0fde827724b6332310bc44e6c61802093b0fdd8262413422eb18bfc877626d631f1d058a890443e76095b0b8787eec138e0bd90eec8fa44104528b18b4c8277261630ce91f98482c62f7217e49f98c324c3ffe168d05f7821b44d222291058e87bac2be60d6b0f0d8593417a608829898c256c3eb6093b0583822ec3d6a241106d0826226463098906c4858244b012c318b788362268630c0104a382d1c3e8e095b0fad85b6c12760b07045d82b6c136a0c411208895427ba3095b04e34b7463dda265116c08347273a30c9304b9835cc16e6095304cf8366c17361ef30af987cac12d61f6b15a88349c2db6173b106887e84116920d184c48362417e2087105e6828743c992b51844987c4c2e4609630b26828741b9925518be08362272a309c705e38256c3eb6094705938789c602126518f76877d274a31e5b0bad82b6c12b61f5b0b6d8289c3e4e1f4718084a14617120c930f95832ac3de60bf305c58366c13d62991058e834745b230a6d063689646119217ed04a94a646171217690fb4823227d23093d04ac827726d231ded04a949a4610da0c91058e8d2443ce92291843682c742cea3491961087baa49231ef306cd4e24615561ff304cd4c2462c9a0b1d1f88c35ac5e2315f30f754dc4612b60b269388c2fcc3e153b118f8e82a4c11261f1305d187e8c6a2335610ae9494467c220dc29c88c2d8415c20c409888c256c3e7624109f08c7c7411261f130fd18dd827423174d046682ccc15d92211851483104117634118fad85d6a48231789057487ba414513011927082a4a40230a9304a382d1c12b61f5b04e38289c3e4e0dc3044987c4c174628e092f0c2a4c138e0bc704ad87d6c128e0b270f1389d824dc3178905938329c12b616db049d82aec4ac134e18578828a249c31f1318708a38610e615d29870c7c7411261f1306d18dd862f7a09dc93b0c224c76c3336106998574a66c31f1d044987c4c2c7a35618571827724ac30a2905788362252c30c930bb58366c1b9a2e6184f68254a6cc30b270b9387c9c194e095b05ad87d6c2db6093b0fdd8271c1b7616870f2382d1c157631a10411879cc15e60a1504cf82a34180229a104d0877642e1d29a1925085e2263433a210fe1879cc3ee60af3050a8267c151a2ca09950c57cc1ad61e4c9e50c25a410392ca18bc48e484494309890544830b419e20a290f5485f4416d216ed068e85bac3de61e8b0bb582f341b9a1f6305044e48618020c1d0b50858241b42081d04864d8863de616ea9310c7a0c13b93a218f8e82d0c13ba093d05ec85c3a584315f30bd54d0862e6217ab0af985c2a50430b4304ee4c0863e3a0a930b418260c6e0137c1860085e24164e0ca704ad85b6c10760abb0f98822c42d42364094e0c30043f8e22410b6d85a8414761f309360c30042f1209c705e387f1c12b61f5b0b6d8796c3e760d3b051d8950241830c010bc482c9c3e4e0ca704ad87d6c2db6083b049d85d6c157625418f98822c418821ec104c882a2414d20a289b20c7b4415121f2905144a9063e1a17f49920c57b4119122418bc48271c178e1fc704ad87d6c2db61f3b069d828ec15121f31045887ca43da20a2899c0c208c73021fc29ec0c782414512d818b7587bcc3f5525818678828a273030b430f8e82a4c13ba0a830fa18574a6d031f431340c260c2ba53a818f8e8208c3f861e831e40c5d0c13b92c818f8e85bf43efa09dc9c40c7c74152608230fe187a0c1b06370184ee89c061a8615d29d80c20041712170f05478a4027a030c010f8e82264193238009c80c5b6c3e8d29018f40823243be63e0185f987e2a5c030a930fb9833cc2ba53a01860087c7417b21dd9044c8326418b20a591c00c277450030c410fa385b6c15b5) (ReplayFast.packedGroup 6 0x16c10faa8310413ba1743118a4f3561ac20c40966ac260c6ec934d584f9877cc2be60bf30435826ac1b6a1df497aac2a4c2d060dc304618b56256ab176d0b544cd561072177891aac599414513d5585838256c128e0b2717008bc6252ab36b918ac4c5561b8609790f5c4f9561b862e5586c18574a6cab08c306e1499563e3a2eb105ec829644b31225585498251c1a8e0b4704ad82d6c3eb60b7b067d87c9c757215d304618db12772b0a5904ee4ae563e3a1e5b0bad82b6c12b61f5b0b6d8271c3e4e1f47170088ce27d2b089906204ba561aa208c89b4ac256c11f5269584ad87eea752b1ef305c54aa561002171d064a85a5417de1e4f0648879d2712b08c30ae94a2561802178906d887ec419922d989b8ac32445eb127158bcd89ba2762b26d9053d4ac562ce20b28998ac7a943d71231586008228415420cf89a8ac2a4c3e8615d305b687a9441b1211584ad8251a7c2b371117004b85617121f890bd487a441a612a15840082e242dd615eb0f7987fcc2de60b8b044587a0411920d110b984bf96104637e5864382d6c1b8d3be5844587fcc2bd623e58af6834727bcb371105134b79611220b289af2c5cc416621711115c4a7963de60d9b137448796198631389f72c7be43c1d2ee58bc4821a42cd21f149d72c7c7415261fa305d18dc0279cb17890b9482aa43e2924e585498224c3e263e1105d1821cc168e37658ae989d963eb61f269db2c7be42df2084e99b2c289c124e095b066d8796c128e22649cb2ca4143e3a3e1104938336c14f60bd9175887ef451612a658b8882c441a9d2265853d8da6278cb1711052a829842e621f410b85857cc141520658f8e8b6942c4e092705ad8336c3d8e0a7b11d2c210c127a0bd896d2c224c3e263b390fd182f8c108609590f638bac416b6087a9352c5bcc3be61ef305f9828ac2f3626049652c2e0c1b8609c705e38256c3eb61e5b1f92c251c18f636989b92c30041a8e1f4705ad85b6c19f60adb1092831026a4b0b830f5c494963f461e8304498fee41b8521258600823e43d4217789b12c7c743f460cd50b41824f43d0608930b1382d6c3db60bdb0f2882082604b254517e285a5c7b712fc59de282c5c487239b89de2c30042f122b790bc082724698a26c51e848262442723b1105138256c2c760d089b62c799411f126c584a38351c12b60b5b049d878ec1a1209889a62c2a4c568a3b4504a38256c144e3f45844987c4c174616e30ae94ed167a123e0895a2c2c9c3e4e095b0fad8289c168e3b3892a2c30042f120c150b0a82c54740a0a110b0882c5c2d2e17810b3388a14688a3b851b424d1163e3a08930f898ec443f460b2704ee8256c18fa1fbb17584ee163e3a3b3904938336c14f62d8585ec8bac44b0b1e5914584e6162e3a0a6b05f585e3412ba0bd514b04da16144e095b057d8b812550b09531942c92442dd522858f8e82a4c128e0d4705a38256c16b61f5b0fdd8289c2f760cfb0f938bac411261f13063e82e8c2ba616e30439823e42eb1290584a38256c144e39b89f02c5a3444312e0586028eb626c0b1f550f9e498164dd217e49d02c7c7415263db9121c890443e7608bb055d8256c3eb616db04e382d1c194e3b1105018580c1b852bf98fff832fc3e2e0cef049f890e463f22b79147c8904263f30c01054985c542ee608f30ae982c9c3e4e0ca704ad87d6c2db6093b0bad82aec50b128f9845d82aec3eb616db05a3887626ef309471db88256c73612b799e048c16266f31fff046f857f4191d2d798fff8215c2bfa0d369cbcc5e2413120d8904848782415e225890514499e618021f1d049d82cec12b60cdb0f2d829ec5d620bd9143cc59643cb22ee8903cc7d6c168d3fb9995c8789a5f731ec5056287e3a4f73096106204eee62f120a9304128289475b13db98f8e82a4c1246243904494e6e618c6089294dcc2fe42ff21e0e90dcc7eec15b62768975cc57ec190936b985838c44454b13ab986c187a941b7132b98fad82f1a4573080105c487d4416a21e810b79877cc3de60bf3058587e2c2e62089104644ece63e3a1f13161c8224a4673262106e14f4e618020d8904c4823c47273090906204a4e67c221fc2989cc7a343f8521398f8e82c9c2e4e095b05ad8289c3c761f1304498342458731fa30f718277248730c0105138349c12b616db0f2d87cec2e762411142c4ef661802178906d882ec43d113dd98571859ca5bb309c705e38256c3eb60b270f138ec4243b30ca71d884fb6610461fc30b418a0824db30cdb04934eb6618c609f1044985c1479b3162705ad857ea69b30b89064982c942e4a2488986cc256c134d20d98b31832ca7eb30b250bf24bd66753216390b85857cc19952b5985c48324c1b8a0bc50bf24b5662ba60a6305b6832ca72b30b250f88834e262b31e8d172c87c727cb30d8d1df44b966136a1eb50baa830d413b92a59860082c1c3e0e095b066d8796c3e760b3b142cce8246d11305998248f42418023f091b444de6672220c0093ccc7f0c121a2b99974c8271a67330b2705e38e2027b331e8d188c4b6662f0e0a47188449666193209dc9cccc2cf413b9299985c48826419252199843d8fa6616b6177a974cc256c150d3699975889a6665d20bd89d4cc32443df21730994cc20043d021751049882cc43df21e909c4cc22442e612899948c82f1a61331f250b194826618da0a6d12444bc66160e1707138cc256c3eb60b2705e388862463317d106204f4661662173105a887c4416223b00948cc7d6c18f5311997b88256c150e0b2719c082f1c3eb60c7b0b838b06244330823181087f0a58331f1d175882f6457d229e90fde85ad42e7a09dc97f4c7be4489137e984f482e4411613be985aa826d257d30c01175882f6453d216b5048687f043d420c4094f4c30043e3a0c35051a8bba613ba1e99062049ba61926097306b98254a65d30c010f8e83264113234e984ee82564188138e985858222c3de61ff306cd857ac4b520b1c93b4c30045d620bd90b2c82a6418813d69860085b842ec20c4092b4c2a4c1126)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39c385fd82d14188931c384cc87e4417713ec3867c87f44188136c385a087a024d871f1d04e38371c12b60b5b057d8251c2bf609dd06cc8798c5a6930c38bd485b4241871f1d1d218271c1b8e0bc70be38256c16b61f5b066d8251c164e177b063d8281c13ba2e010f5c87bf43e2a167904ec4e90e3e3a17c305e18b8043dfa24349621c330c2f8534438b3d823ec107208f89421c5e242dd209e905144fe0e18720db897c1c2004111a342c93c1c79a42ce53b838492879b415220b2891c1c7ed417e93d8384ad820ea5b0716eb11fe8960e3de60bea9cc1c7c342baa0cb498c1c32942be20c849f41c2a6c60061e9a9b41c26247a723d809d41cb80467012a838f76820d41b992283849d822ec3e4e0a8917008574c3c120a6505148329455992f0384a387d1c12b616db10dc4ac0e3e3a0a9305018580c17852d0394e089b026a070c01047089ee272071e5b0bad82b6c12b61f5b0b6d8271c3e4e1f471c404a80e10f216d09901caff4122522038b98824c43dca16f9048985b445b6a0a9a9801c7bcc17e609eb058e834744ffb1e6d0b3689bf257fb161319fec2514134523fd840085c742dd609eb0f7982fcc2de60cab1116487f619261fff0b598790a6dfb0c75055a49bf617120c9305c58366c4b2122fd84fd8be3459fb1e6306424d3f6171217310598822442f5208c8907ecc2343cb60d5b0bad8256c16b61f5b0ffd8271c19f608bb0f938904472fb2e0114bec330c62fb317506e1485f610020b890b8e8324c3ffe233d163685a041b2e0d010bce8c2b46b5a16eb0f75827ac2bd61ef30af982fcc3fe6090b05c5829ac2ed6091b06cd8296c1b16088b1fce898f41a8a1f090b848d2a42fe20ce50b7c823243cda08910638824c42f1a16d104ea822d4196a0dcd06b187f8c12a61e430b19821d45ba1233d840085c742e021f0104408d6b44f5a302d04ae8ff3412fa0855055a498f610020b890b8e8324c3ffe2c6d0b40877a418ce0d970bcb831dc3cee0cf70f7b877dc3fee1e01068087a742f3a35ad185685bac3dd609eb0af587bcc2be60bf30ff98242c3d160b8b0b55829ac2ed6091b06cd8596c151617ab06b58786c14b61e9b04458ea64136e0bf9180e879f42d6e0ac51fce8917410da1e6d0b3685e341192095318b687e941ac60bb3045a85f3413aa09a904a185be41661245d988e8ca7410aa0d350bc68f6727f3b0b890f76857b4119208910b98824c42df216d09ecec2e2419260dcd05e687d8c1ac61fe30504826a412a60b3104988339414ea1632994ec324c3ffe08b504ea82ed42cea1e7506818220c12220bd30f0987d8c3f6e08a50f8c82ee416f6177b04ad82d6c3cb6087b184689da2623b0b890f728251418260a130b9882cc411220d710464857b41352082d0be6834d41a9a178c980ec2e2419260ab5042a85ddc2f1a316d137687b9411ca173105988224414ea08c90af6826a42f9a0d630409858cc12a526ed864982a4c12260d130fb18358c2e4616b70fdb8254c158a1dd304f8822943e320c8504fd857ec12b60b5b0f9d82c9c100e241117008574c14ca1f1498b6c2e2419261e6d0b36831d4551208c904a9824c413523c6d86b185f3258db08010b8e8eab4150235ad181689eb412ba097d05ea832d24f5b0c9305f587fac3de60bf30b7585e6c5d5935ad864987cac195629ad8f7982fcc1b3609eb1756c2c741a3a26ad8b368b982755b354d1f96820042e3a0c95054a822d419560bf304f58c2b6163a2a89068e4fcb62e3a262d0f728eb3412ba097d1a96832d4156a0a5512964d4b67d1a0c929296c20042e3a1fd506de87a04122616f30f7982a6a4c5b08010b8e8a7347c92222d98168257412fa342d865a82ad43faa282d852a87a02605b0c5506be82ad27f9b171d04ae825f417aa0b63065a87cac19561ef305f98e61413d6166d058e4a7362de61df310e6c7bcc17e60b0b0b7587e2c44913acd862a8e632559b094705a38256c3eb61ffb045d8933648221f149c66c2f5416c60cb51c488244a7e9b08010b8e821b410aa2291058e85a54176a16eb0f7985aaa6a9b0b89064982fac3fd61ef305f985bac3f16179b1326c2c741a3a1e6d0b3689642449b171d0b75827ac3de60bf305f587a6c12ba097d0bb18244a5f1b1f1d0fdd827ec13b20d05052c8216413ba0c050ba38963619b61efa9cc6c324c16e60d7d055a8fa363e560cab055587bcc17e61ff306cd827ac13360b1d068e8244c2cda36089446c2ed42ce9308d86008338479a93f0d8600879843ec20c409386c30043e3a0a9312f087f0c45ea0a270b138789c1a4e095b05ad87d6c2db61e5b0f9d82eec2cf608fb04d387aec3d8e0c070b9d89044736a0c4118ba83384198208c1041c85a2443ea1fe50f9985de411f215d30421820341aba29f58b3985e1416b121f58bc482a4c3e2a2ee50f32828a42ba617330b5448bd63e3a0a931cba895d4128e0d4705a3858f41a66095b05ad87d6c3ff616c7067d822ec6aea08429ebac2764117217789abac904462e925758f628224a72eb0a930f6289d8262eb178905498360c2ba61e650f8a85a9419720a290418823e278eb0c8d04474b1d66d2a09c69a3ac7c74164e1f2704ad87d6c138e0b471e4087f0a6f6b175b13dac9d945c013bb5851387c9c3e8e3db491dac228c2c653db58b62895a25b6b1ef304854d6d62c7a09dc92dac599419f139b5860082a4c154208a1118a87de43cca2e55041c4ead617d61ef3060d4cad610020b8906498254c4d4a0d9b042d87a043de60c0b05858212c5d2a0b30939ac27642ef21f19041c4ccd62cda1632919ac21942cca3934969ac2214190a0b4506024e4d614520c050af885c12426b17510f404f8d619460d250b194d8d63bd60c0b06954e8d61986168d05e14c8d619f60b5b0b934f0d6118617431a1ac574c486b09dd103c87c9a506b2fe5067a4c0d6118216890650831025fab08c30f328370c3e2a17c7066d8281a47ab168d0b7a4f75618020a93055082284462a0b790461820e43d4a15d2976ac30043e3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f305f985b2c3f1608c90fa88e8ee2f4a0a78951dcef0c3e39323b86368a0ea44770b8905c582b2c119217a50fa8831e250770c9306cd8596c1766095297edc5e24183a1f75067a832a419d933db8f5b8215c6f313ddb840085c74152a1e9506d78307c52c131db843185c1243b70cc30fbc4fb6e14ca15d2976dc3004138e0dc704ad82d6c3cb6177b18e18310259b70c010f8e82e543d3e296b141a8f854110d3f5b842885aa25eb70a930428823b47c3615d295adc5e24152616650f32828a42ba60cf10428823b42d51315b8f8e82a4c3e860b431a1a4d96e1b42090c932dcfcac65d60b0f0b338b16a44b70db910518208a58b71eb70f878215c111e0b8304528263c54360c15194d4de6e18021f1d06e18271c1b8e095b05ad8796c2cf608fb04a385dec1b720bb9061c8366413320cf904ee835641881329b8b4785e3c191e1f1d054989044559a1f3b065d82aec12b60cdb0b6d82dec138e0aa706bd8329c1b862e630ae98230c1a860c3904ee836643d713e1b97ea8bbac16b61e7b0bbd8fe0a5437168f1ae98271c1b8e17c704ad82d6c19b61f3b059387aec2d4e0a071ef587c524fd70b89064987d2414920b9311354f7ae2f120a930bc78323c13e234ab0514825945cc615d29775c2a4c100e0dc70f8a829cc1b8532eb8f0a833cc3ee6098f1c7582e0c111d38eb8bc482a4c5b56396b0512858942cee1faf0b37831bc4b561eb90fbd87d6c3bf609f106824e5ae5cd6088e94b5c30043e3a099505ca833d25cd70a930f5b85e3c3e1e168f10358574a44d72b590b15834ac2be60c0b0575877ac60d70d6d058e481ae164e08a704ad8336c16f609c706bd896ac3d723a35061c4b6ae2f1208291aa5496ae161e178f0f8e836644956095b04e385a3c5c021f270fad82d1c13ba168d05a182f0a6957085115aa492ae164e168f17004a2ae7c920cb5101182ad27e571f1d05498f3cc72161e150b8a833cc3ee6362b066e8280c12060b170f1b87c643d720b7b15c585dea6c57288b05c18c72c2bce16d70fd78787c3d3e081f170087c64164e1f2704538256c3eb60cdb0fdd82dec13f616fb06bd827643d7209f1061c8341410b20c0498e5ccb2c16be166f0ff382b7c3bae1f1919858b80265971789054988d2c2c4a0ae70fab827bc3e321eb905bd85dec12b60b5b0f2d8251c10f6308d1b4c48d2e6a961f1913258a12a6a970c010bc4830442c220c290b4b8f92e1b722e011b8882dea4c970c010bc4836c42f621fc9045b8b8041a0a0b2704ad827ea50971f1d05498b62c12460b230582827ec2bf62b8b84ad82d6c3cb6087b12994b62e180209f11b318c23417b21fbb043d829ec12b60b5b066d82bec2ef615fb059d82ee41a0a0a890fc88e4e41809288b8549831bc2fde1e5f05f387e7c13ae15d30f8c8cc2e164e1f2704ad87d6c3f76175b12994e42e3e3a0a931b058280c17063f7305cf4d82e7816220b1fb982e7c2cde200a9105cfdcc103d3c0b8f8e82a4c2c06090306e1822943e3230929005cf84c6b661fe70eeb87c646b660b5f19f9c22945be6095b1a194b7ce3cb61f3b12088c234594a0bd9043d831ec58c60b5b0fad85dec180e1eb906bc87c5279e70c010f8e830641432161905bb8276417062c929fb9c5e241526317304128589415ce1f570fd7827bc18de1f1905c187ae46f26249298b9cc2cc69660b831ad98579c2dae1e1f045287c646ba609c704ad87cec2cf6241106e382f1c2f8e0b5b0fad8336c2ef60c7b050387ae413b21f150b3c830e26b670c010bc487c7455660db10bd882f243f9208a50f8c8de4c7e252ab38bc48a2cc18521f191bc98f38a696717ef05f38275c516725d31f994c2ce3cbe0b831f094fcce3e3a39330f4182774128e1f470f8c88cce12b616db0fdd82b6c4a67308d05ec4e4ce3e3a08a50f8c827c46cc6343318468256c17b20947043d8277416b61e63175c4d0ce3f760b7b04e382f643d722a231846830e42eb61f5b04bd4ef4e3e3a0c9904ee8251c12b609c71ae9c5a34104525d38f8e85d743e3232d298e9c2a4c3cb6175b04ad87d6c138e1f2713808370a65a73793054982e0c1b061f9f0452827c47ca6095b0f2d87cec15f60b271846890442ba60bd9043d831ec16b61f5b0afd8301c1a0a1f150532830127ca71fbb04fd8276417b20d050f2c8c234180a258d046d4b14e16860dc29a29c2c2c11161ef30ff982e2c2bd638e9068e4be4e61b209c69bc9c30042f120a93045287c6475260b5b0f3d85dec17721eb906088589418721743052c8370c513209d89d49c7c7410f60dc704ec87ef41b852c9384528824c10f5249395f18b78c5127095b05bd4c24e1b8e20939f4c87ae27e270d0504fd857ec3bf6095b05ad87d6c2cf6094705938371c3ef61ea704ee87ae45eaa0c389f09c7c7415260923059185a5c114a1f190582827ec2bf61dfb04ad82d6c3eb6167b043d8371c3ef609d90f5c8c55418712be38f8e87e443be2376305dc4b78e18021f1d0f2d8251c188209dd0faa8798c3e7a0cc705ad821ec13b20aa105ec48b8e3eaa1f749e71c30042f121f1d0452827c44d862d630608858441b72376385bd87dec12b61f5b04a3877ec59fa09dc96b1cd98c611a0bd9043d8b18c16b63fa30b538b98e16da20d89b31c796c2eb6095b0fad82dec45fa097b10314b18e3f76087b04ad82d6c2cf6177b1031c30e43d713fa38f8e82a4c45fa095b04a382c9c13ba15d30f418d9525b470b890b98824c42df230c294d1c5c74192617fd0401825d25d470d1104644da8e171217a90afa85b4255471789051482f446a453ca38f7982fcc171609eb058e8347461471e6d19204828e7d320dc69f91c2e24163a0d1d0494891243d220b8b0f798582a7a470b1d1c11834726a4717890f8e8796c3e7608fb04a3828a465d209dd0b3285d0c19f12a238fdd82dec62aa09d89e11c5c7419260a230b118784a70470a6d063689bf260470c75058e4808e100229cd059885cc4164236c29de1c27745787094705a38256c3eb609c70f938b8042f85) (ReplayFast.packedGroup 6 0xc41051482264796d368f8600830542c2a0db905dc830e4113232e906618fb0a491f095b05ad8371c6c1d308f97008a7dc114e0c39066d835ea4e1f094705a387d1c12b61f5b0b6d820ec11760adb1c074e43e3e4e0ca70fad85b6c2eb60abb1c074d83e128e0b2717008a03a541f09c70fe38256c2db61e5b0f9d828ec701f35031ce34a03e3e3a17c3041182ef45fef1efd04ee4dfde128e0b470fa38256c3eb616db041d822ec15b6350315634e7de5126094694fbc78547c9531f78fe08c05a43ef0c010bc482a4c2d4a1ea505148574c4c6e1fed139b8268453e934f78bc487c74152616a50f52828a42ba626370ff68dedc2c1216730486821f416b13d778f8e82a4c2f660ac30ae9827743f06093305dc85cf42de93677965b82a4a4cef17890549859943cca0a290f9d82aec12b616db04e38329c5caa17c2903bc2e24676e0c9297dbc9edc171137b78f048d8da4f6f0b8b0b2587ea4119133b784f6857b449113db78f9d8b35c12b6177d17234e6de2f1209c706e38256c16b61f3b0b3d85dec14520c390b52836e2456f0aa517314f2de2d4a0bb8965bc23cc2ee615d2925bc7eb42de938b786218330c18f20d66905bc7c741526168304c18d0d24e6f1fed1eec4ecde2ba609830bd1823b419653d3798ad8a8ea5a6f1789054983074155208b306764c4de48220a88909bc2294786d3e378fad825ec107136378ff682da24c6f0a9304dd82c9c16d21fed0ae94f0de6fae324716ab85f0c15fa094718ad8256c2f4609fb0b824df5e3e3a09c706e38256c16b609470afd8c76c13b935d78f8e82a4c13ba2a3b166a82d1a43af1ffb05038256c19b609470be38b55a55af1f310458827441b220c40966bc7cec1176095b0fad8271c168e2d56906bc7c743cb60adb04ad85b6c138e1f4704ee82bf42d06082296abc7c74648e0afd04ee4e55e7a4e26a694abc31e4125d3157955d821b410aa32a10f754d95e161616eb181185cc254af08b50f9587bcc1b3626e91f244d15e19260bd30f514e15e3dd615eb0af987fcc1ad6088b154b4de5e47ca08c893cbc354477ca0b3095cbc57cc164209210fb587f325b2f2abb1f888d85a4b2f0d551b4b4e65e176a17ab0f3a4c65e3baa0bed045a88e0c3c3936978bea822d24d2f09d50f7683732552f1731194bc20043caa0d4104a64b25e11263e870f894925e2caa095c9c4bc5bcc3be61ef305f985bac5e2f179b058e8ad9c1a393b1786cd827ac462d33178bcd88c5e163a0d1d05c48324c13da15ed10d44a45e17120929069482ce27c2f2ea704488d0826c2f085513134985e2e22342114d34a85e19862798990bc2e0c114a379a9e0bc79547fcd2c17840082c2c3e56173105a0822d2602f1f1d0b9e85b527fcf175f17f3c7b144e4d37e78536859c43c3a0acd0f264cf9e171216f30ef987bcc17e60b0b0fc585cc472920b3090f3c260c11da16f49773c2e242e620b3106888d09a55cf171d0b75827ac3de60bf30b79832ac71cf2f83055a8315412b920e785c48324c4dd2264c9bb3c7fac6a9a3b6785f989c5256cf0b8916c88324a46cf26e9058e89ba44b520d1c92b3c257412aa1e8094b3c2e242d1a085f17538d3f4530e35e5046485e342ebe0a2f04d485cb4604a0cc30be68258c3e260a270f138256c3eb60b2705e389c341b8533a78b468217c7f3a3a2696d3c2e2419260aad0b5687872534f1711052a8a68a434f0b0b14f28d14a5d4f08910f36835d24d4f15e91f868deec5a06221904a382d1c12b61f5b041d822ec558d30a7840082c2c3e560b310590832d24e4f172d187d8d11c3f862c27110c4f49e15b639011c634d49e10020cb5055a87c843caa1e809093c2d443d013e278bf28d8d416393627861c8eae24c4f086d0b264e89e18ea1e1c9513cd11c61f61fc31c408b09e7bca24e49a13c23441191242784368e91a704f09c705e38256c3eb60947063d82f646d3209190f1c87d3a678f09c705e38256c3eb60947063d8c71a738f0c0110e385e22638f3d6918a34871e508608b10f98827441ba2208906204ab1e1802178914218dfa411621f311fdd828a2718f1e5b0bad8256c3eb609c70f93888626e8f214719a38f5a47c8e1e5a99a3cd81c5ee2095b059388864178e1f5b063d8c51e45f62eb090a3c251c7c8f095b1723c271c648d364786008a1e43e393a478b8687bb43c3932478fe18ebec10453c478fe18da0410453447964382a4a488f338704118271c178e395104ad87d6c57860b270f138b41a570f2ea30f404ce1e4bc2168304c18c56c3f8535878b9882c443e2232b494c3c21b4191a34fd0f0e4fa1e3e3a1fc3041185ef46b693a8786008bac417b20a9905d083102590f094705a38256c3eb609c7051387c9c3f860823044987c4c1a6628e09583c3004128e0b4718988d0c25a0f1f1d05498224c3e2608630bd18d442420f09710f404f81e3f8636fb04114d81e3cb60adb04ad85b6c3e8e2f709103c2a4c183a30fb0fe18208c49ca0a270b138256c16b60947059385e1c148e22191d7287d342e660aec96fdcc3ec3f8624e505138256c128e0b2719c04fbee68ea15d2977dc30241b0936fb86c187a0c62b53afb84c185a0c62b532fb8eec88bee17b20c010f8e82a642d3234e89c7dc22943e2928fb9d44828a261f725e116ec8e54457852f7b855e825726ef7080105c482f843fc20d3899bdc230c2ef1237b84898344c1146317a9abdc25743fd60bf30bcd8c5ee1ac6095290bdc2d8464513e7b85c485bac3bd61ef3060582e2c1a563f5904644f1ee17120a6d06368e08c11923269183dc7e945075207b8b468217a7f770d910f68831026f770b270f938256c3eb6093b0bad8fc346f8220c09addc2a34515525bb8f9d8f74411760abb0fad85b6c168e0ca7125d49aee194e22189d5dc323475312abb843682234163922bb85468a732797717890f9d8f604738524bb9640888627177167b047d8cd526177164d04a6829b41ae12f3b85c485c7419260aad0b5685b7c2fbe091d04ae8960c2dd5253b85c4827cc3be6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98704a387b6c3d761787060382f1c167624111cbc87e34a2421f152ae093b0451615121860085e243e3a0a930ff28299418ca15d3051487db415e231370b548242418820dc106668298c1a662c5304ee57086171217890649837143f8a514125a08293c3df252c10fdd821ec18f60a7b04ad82d6c3eb60cdb0f2d87cec128e1edb0afd8301c1676308d12088e5e4f58255c10ff28319414520af1189b82e141a0955c18f8e87c549d8209dd138f830042f121e0904848222414520c4104548335410414ec1854982a94194a15d304f18f2eaf5830c01054c827c418820909189b54b063e3a0a930eec82764611a09190f2d8356c2eb60adb1b8a8256c16b61f5b0b6d821bc3ff60aa70bfd822ec3e8e24110b4c8a87c13ba15d304f182994108a09050f8a52d068b021fbb043d831ec12b60b5b0fad87cec2cf6177b0603890443e3238fb0432830e415261fe5244054506164e301f0f935050612e60d730fb285b942bca55011ac3559062e5a4e80b320cea648c830b0b044587bcc3fe60b8b06cd8c17aa4830bf316ef589061002171d054a8307c68d16c418b8e87bb413aa0d1d0b75827ac3de60bf3053585dac195621690bc689a5c157a0cb4afc0c216410ca1778a7c0c5bcc3be61ef305f985bac3f16179b34405ae061616088b0f7987fcc17160d9b0af588c5abb031f1d06e1833e43d063b94aac0c799419863e54a2c0c7c6413b179818fa388e24d30316db24c0c2b6c6119718186e18d0cc16863d00a0c0cc234fd03168d1e9357a0614c208610f4053a06f6023024bb40cc23468221f26b340c5cb46049468185488ac52f5030b030b51858cad5030b63154152a062e6238990b888cad2c5030a2d04368909c51195c8185c68e55ad9031ef305f982e2c762d54818f7982fcc17160d9b04f59a2064dd22316a440c7ae414ca2e54a840c330c2ef16081840085cc416620b1110935bc06144e1e2704ad87d6c3e760c0712665ec06611a1e5b0bad82b6c12b61f5b0b6d8271c77697d01860082b0411820bb8a680c2d443ea233feaa80c2c2c11161ef30ff98366c12562604a480cd4a43e397101840d82572a2030b310fa88f462820317890549968043e2a1e650b328574c14521f6d05789c002b4030c010bc482a4c3fca3dd50620833042d8216890fc6823342e9a0b1305998f3942ba60a29046189e0a9003337b0ae95c006180230350b54580062f121fe5119a4fffe18021f1d0eec82f6414b20c5917744cffe10020b890b7982e2c570d35ff844987c4c18fa399894ffc200417121de105f085f842e921ee70f0b8312414ce15fd0b168324c5b7e3fbf0ef3824c41616170b044587bcc2be61ff306cd8332c15d615eb137482c741a3a297f06368b98252ff0c9306b6828cc1066377b0f33899fe17063a7f860085e242d1a3db719238d2fc4c5e3d27042887e441452231912774fefe1926093105858222c3de61ff306cd857ac4dd22eac96dfc7794737e3abe92dfc263477dd39bf8649824c4637f0b0b044587bcc3fe60d9b0af58bab2757f1de70f7c85be43cce0d67165fc2e0c697f168d1317821443f2231ae985fc324c163a0d1d06368da426e7f1eed04ea834745b020bf4999fcb97c14622d3e9e9fceee460492d3f8bc482a4c47be1ec90ba98234c2d1e363f18468937a6c7f223f18468ab7c104639df0fe1488fe1802308d156f8208c3f863bdf04ad8251c104e31df1032831043de236249defc7c743f7616c711d248f7e6bbe308d11af4b77e14360b7c9aefcb7ec4ebe0b0e9cefc5a0c520a31df8f8e8f84413ba09270fde8336c14f61dd8956fc271c178e095b0fad8251c104e3d5e926fccd9411261f1310af8251c12b609c71cb287f0a4ebf290506318c51c762a089291afc2c3c5bf53d5f8f8e831ec3c4e1dd90f898ece418fa0be290afcfa1c51323698972fc796c15b6095b0b6d8271c144e1f47149c4f17e17f22a26962fc35042e61345f86318224c79b21f04942fc32346bc9305f8af58839a40bf1f3b045d82aec12b61f5b0b6d8271c168e0ca71d414f67e2eb627b517544d67e2eb627b51c814e67e180222110bc44c67e19862c9f0be18271c1b8e095b05ad823ec2ef617790ff287ae2593f0a1517008c8d42ef1389f85c487ffc17160acb048d823242c863a3a938fc27c4626d3b1f85498a47c2ba60dc704c182d6c190e1f74928fc2764120a1f84948fcf11c1525311f85038875c19b6177d0be38c91a4c3f15e306224e87e7ba217c2950fc260c456d321f849d834ec12b61f5b04a382c9c178e2cef1d414c07e12b61f5b0fdd85d6c611a1dd893f7cb3bc668d3bef93878a83c59de3a8305938f60c721d35ef8b8e835f412fa095c94f7c221c491e0c8690f7c7eb447a93eef860085e4411da16a90be088f5255df0adb175485b6c3e8e2cef8f8e823f45fed24ef860085e243e3a0a9304e38371c2f8e095b05ad8336c3cb609db0f9d859ec150e0947059385dec140e0c410514830e45c023c6f05a187d0c13ba15d3064c8cc5278df0c0105498bebc2c2a1fe50f528574c4c6e1fed1b2d4bebe2f121f1d0f5c8326465d209dd0b1a824341ad20c690f3487c5419b217a098d7c30042f120cc312578271c12b61e5b0f9d823ec18820a290be8831644b6924af85e1823f4748528af9317828543c2a2e01184782c9c2e4e1f2706538330c12b60b5b0fad85b6c57860b7b067d85d6c15760bb912c78cba419f1262f9fe78d83c501e17c304118256c168e0cc30f7e82dec3eb6315b04bd8d89a7f9f0c010f8e82a4c138e0dc704ad82d6c3cb61f3b0b3d823ec120e0a8704a382c9c3d76177b0f038321c2d4e368f15c78c93c1986354f05dc82264193232e906208277455460cf9047e820543cca2f5b0ae985bd419663f5b05a685b526a9f1789054987f942d4a1ea5067c828a42ba60c59052c87fb4549f1e3504864c93e18021f1d0549830e4736e3ab904dc8574c11320c990fa187fb4188209dd0b1a82432571f0c0112c7830e4736e09b90be88fa524b1f0c010bc487f441062) (ReplayFast.packedGroup 6 0x1e6d155d8232419be0d5118cb9a6842c86085914ab56a262cbe0b83176d8d74ae5133f2d1af79ab847e554289868a9f2265c020b270f938256c3eb61fbb0bad82d1c59de5308ac44c5c741926097d1add832d4d5c2170b0f858222c1b7a15f305f987fcc3e361e9b0af58584c12260b1d0be98cff2a613308d18a358c266bde73e0a184c2fac439a1feaae84c5c7419261fff0fce8317417fa17fd0ffe8200c18060d170b1b827dc2ede0b1f04ef878fc1a7e0c9d04ce9a4443d1e0ac524589e0245c020b270f938256c3eb61fbb0bad82d1c611a2cef1b4c8fffc3e9e5d1105175e02610021fff30b897bc41616170b0f858222c3de615f305f987fcc2de60b8b0665832ac143615eb0f408985c10be55f13c1882dcc2e7e0b7d0b46857f4782e0ab4aaf8c2e2472b21f4f05c19e8c416e60b1d06949fbc459de08a515665fbc62d1a4950af78c2e241662173104a882444b9e21f891f0b834443e222a15042f8fc8c3e9e0b7305c19e8c2b9e30b892ab8823242f521f5105178330caee20a3936d88ea64688629cd042f8256c16e6168d04e385cfc2bfa1fc2abb8c20043ffe1f4f32e887a042de629cd0f7982dcc2c161f2b0b758306c16fa1e911b7e87872aae308010fc582fcc3be61e81130b82c4410be79d10fa7585c610020b890fff8280480e20b730b9f857f490e25271046482e2c3de60c1b05be8c29aa4e33e17042f991c41662173105a887c44145e2cbf0fa7591c62e1615f306658e5644cfe1f4ea438c354416621f0b05f9904c280e322bb1f249fac43e9e5d110517956c43de60b8b36d885c2c111615f30ff98332c2bd60d1d1cac8c90417116db185c485cc4e5222948aad8c2c2c614e0b311d4c879f412a2085f066185a3468863dd10fe15fac614725ab105c587bcc161616eb059885cc4afa20b1cad58de2c410be0b83215882cc416a26130a158c2c2c2e16088b0f79857cc3fe6172b0af5964c4163978b185c48f85c4f2e08c8a458c2004171209a5050a9a3443e9e5ed12c1882c2c2e161f0b044587bcc2be60bf30ff982e2c1a960acb0b95832ac125615eb3f1887a0482620b73058e8347461465931842f82e0ca2620a6d12cb544c6447661319a5f828ba826317d510b45f8c610020a01130b8217c17067431351882dccf463173f0afe8e9fad4630b89058e9e0c41a520a6d0bf285d7c3c8a173f0afe95902e86316af0fcc8219410f20a2ebc18cde5c17115831859885cc412226bd105c587bcc3e5616eb34e882dcc163a65d12be8c20043d023f230590831d411696bd1840082e24cba21e8105a883544145e08c90661858a47c2e207b133b597464c2e085f3ce8c5a34170628aeb4e8c20043ffe1f2b060d82df4156a30a71b6157b462de609f30ef985fcc539a1ef30af982fcc3fe60b730b7282c2c11960bab0b7587dac3f161e6b0b9f82cc42bfa29671acf8c234704e3e06b468c7ffcba220a2f0f32821942d5e50913a2882dcc2dca173f0afe985442de609f30ef987bcc2be60bf305858232c3e5616eb060d8342c3f1617311d4c82df410be0ab518538ce9c92a33d9f19238c234704d6151840082e2494a20b310b989ca4416221f110f408232416421f8b05f9885a294a308010b8587c2c2be60bf30665885a41a720b112c885d146100222bb1f24972443c4a0b2525c8879f459de35bb055a832d4a0c20b0b0baf87bcc6a4e1e550f6587f2c3d0208050b9082a12972343910f7982c2c75324690a1c8c200417120b8b06a587b2c3f9608c904029ca442e16088b0af987fcc12960ccb0af5834741b520a850bcc828042e320939064891a4610be168d28708f67c611a3346b948c20041662173106a89f24616221e80ae48c5f947c4e0a2b0495834ac3de61ff3060582e2c11161deb17f483472a1231fff0af2823942c8a1e451f2491c4416fa0c1b1b248286a8e2308011add82ad42e1615f304a58332c1a721e3905a085c62ba2333e7304082c2c2e161ef30af9888ec19963958ac88c5f543d0169118fff82be4fc221e3f0bfc87a3a822317f90f5b5f846c82217f90afc82fe4151e0d0f3508598461002171d064a82a5454ad6a11b608928463eca16e50af2954042d6e1e0f28808243ad82316b70f078243cd7025100b208c7ffc3bee08ef0f8f8777c1b1e09f90efc878bc199e33e7304090504d7014fe196248c232efc3171d1bb3821547e9a08b50eee9f982d7c30b8b06cd88d9ae7c308010b8e9478493c20ab5065a82fcc17aa17d50ef987fac4acd45e1858e8347418da0a6d103b527863f1609eb198b547863e566c81065550786163a0d1d0ef692382ddc30beb0ff587bcc17e616eb0bcd8c2faf5c31df31f008e25ad5c308012e7082ad417d61e550f798c29c3d015ce1840085c74156a0cb50f2a859543d021fd504ae56386171a37f716775238617da2998b870cbc441a3950e185498251c168e095b0fad8271c3e4e2681041155d861716084b0f798302c2dd6085b137483472e6c30a590ba1827644d2a38babeb0c7eec4e320c7ab6b0c22943e321eb8bab0c2a4c2ba60b6d1d8f51586144e1e272cb0c256c3eb60b2705e38a47aa2c325bf05c7585862cc20c610f405f9862d7a095caf30c7bcc17e60b8b06cd827ac41cd66618fdd877628cc32f8304ae5e9862de61df30f7982fcc2dd61f8b0bcd8839a84c30c37059b832dcd0c21ed6a630c307cbb4174618f0b82e242e9208970f4b8779cd0c30b7310be52186168e3e371b92541861526094705a385d1c12b61f5b066d827ec11761f270f7d8574c2cc66000b5d0c7f441062399eb9d0c5c7412261e131e1182f7413455da185eb823dc2dbe17df051f8b69c5b06179ebcd0c2db4130623d4b4d0d45042f120a9337908c2341ac20ce10f2d8356c2eb60adb04ad82d6c3eb616db0eed85aec3f761ffb04e385fec11761f471208982843fca0a6506328574c14521f6d057885aa4a1423e050b28542861b067180b050c7c542f120ca51ec08947ade431f1d0eec87eec10f60c7b053d8256c16b61f5b066d8796c3e76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7533208783afcf31f650b7285794aa014e798b5f905043d9d5679a53498c2417ce57b905798265ad4f30b2d1f2c529e6164e1f2704ad87d6c3f760b4718a3571e617063a34b63cc5e24152657b90412830942c4a0ae70fab859dc3f5e1eef04f79dee41b1a4a58bfdcc256c3eb6094705e38fb62ef7374d9058755ee62d1a1f1d0549926e418460923069198c242f1e1ebf056285c4c3c4e1f5b05e387f0c10460cc305c1834bc2d9e6b813040526e618021f1d335c83064143216f70f5b9dae49d730ac504ec5dae63f765961063d59ae618021f1d285c826541b2a1e1f0b4f9ae04c5730b310b988254412222cdb05c18253cdb6260812bb085f3c2dda2a16b45cc24442e9e0b832aac542e63dea0935279c9fce62c2e08373a6c85a3a9e73205f19238271c1b8e095b05ad82c9c2ef616a739ec9a4e4aa7274d905c79e164191e630917f387e3aaa731f3731849e164156e2fe70eeb5a4e610020b890b8e87ffc1662173104a882444d0721f3731848d6ec156e2fe70eeb927848bc20bf30b7587bac16d608eb0f79857cc1716091b06cd934043c161e1b052d9b6c4b431683992089d364171e63090fc78bee45fce0c8f22f085bac3de60b8b26809b6c4121e1e0f066182e0cf5b173d9860085e2418220a110b0882a5cc612099717f387f9cd7020b310b98917842dd61ef305c593404db620b6704b39516417061fe506dc5db6610020b310b9885d44f9217ad9854982294642e3e1b1d9b899daa5b37859059882544e4b2545906378d7941b9d74d9aecc981643e8a78d8a26cc31dcfd5178d98bc482a4cc2b2505906d682eb42f5a0cf7041f98c2494d2163f0fcf82bcc2d1a71593c2c82cc42e6209510488955641706174f3040830bc19861fc315cc87832aab308231bf282bd28ab31e5b106b8256c168609c70fe15c56616be172d199f585662f120a930412830942c4a0c770f77929a418de168d3184877bc15e64a59b5c09c9661662173104a882444a8b20dcf30408593c1706225aaa2cc330c11f22c750fe15e1661616088b0f7987fcc2bd63d22a82cd6e6480b16059864f9984280b3171d06499366414461e233f5485afcf7322d9732745ee66ac820cdeadcccb804164e1f2704ad87d6c3f76175b05a394c22bb33171d042e974229b336599049a9faa4a8d16599840082e249a3209e12c4c9ae0416621731214c87a3455de7c9906a79ca64173e45e10b7587bcc9a021fcf10f28a2647401729985968dae4560e3158a14cc36346e8d7c99b6d898204aec21fcf0b76887947b32211504e35e266678e3246ac4cd1904753238991af282cc42e6217110f40830841aa208c92bb085bb418021e8d15778f5a418823d9904a38256c3f7609c705ec887941132084ea68cc200417125e1923208e264166217310b8887a041aa208c905c587bcc2dd630acaf0cdae04166217313b7487bd4fd5235bb2e949dfa2b4337419050082c8412421e91045a885a412525c198bee82af419066568ba0cc20041712171d0fff87a0467fe0b4106a085ea4175208b50b5e8257412860bdd2f748ca5aefd3080105c485c743ffe095f24f082fcc16d64ee922f085bac3de6090b048d93404e2d208bd04ae885a4128617dd05ee82c843d0233ff1b518350470ae0ba92f74c35342d9a323aa774d5904173d76e9bf5499ba2add316eb22f059ba61002171d1add974a454ca0d4f0f409b6c4e5220b21049087e2c116a0bf30bee9a3a442d164e9ae948597a89d309c704ad8251c668d68e9855e95da4db620b8b0f7982cac2dd645e106aa5bda6416e168d14f785bd2aed30b890fff8fc8c2dd61eeb0f79857cc1716176b06cd85cac3c360a5b0464835541906092932b4c324c3f9a082d0626827b461320952b8b4c7f3c19862b9518469f9a674021fbb063d939a612b61f5b0f9d823ec164e0c0705e38904462f94a69840082e24b8d2464105988e264ec915c69840087a042e226b810b98551a61002171d0fff82fa42fd21fe90bfb834043d3a179d050785b142bfa5ba93dd48aaec10aa09eb292082ad2f75356410bbb56ea61aee6b81059885cc412227da93ce8826dafb530b890f889a4a41192168d0fa88abbc648e0bb718468271c178e095b0fad8251c18f63ffebf54c20041712171d05b988aec7c924309361482fa42fd21fe90bfb83404158a7d2935c082cc42e620951048896ca4136e5d290f889a4a459de08fd0f7e823241a8e0b470b4687d4416b61f5b05db833ec12f60cc3041c8db146bad5b2985c187c64114a432905dc8e7dc59dd43298f8c8cfcafa53217d06bb574a62d1a2aef2694cc91c138e0bc704ad87d6c128e0c7b29845a4a617120c9305c585e2c109657610f79857cc181617a9046585bac1a1616cb042d82c74c45209531a6c820cc3c7162298649877b41b6609b315015b0a61002171d06499dd243e8a630905118588c3c460a9d0f4985e4c9e920acf2fa4879f4b7920b310b989b6c41622178b15cb87a02b7930801060082c2c2e161f0b044587bcc2be60bf30ff982e2c2e961fab04a58332c3c361e9b0af58f08c163a0d1d047287914128a09af316487a04148252c90b2f9e0c414da0cdf34d085964fd020c40a964cc28c171162c9840082e241402171928648b65c6e2a1e6d066f87f64119269a105a88c65c1732389ea864c2e243ffe1f03148b8c902be9335bb26a48584a9e930a3923a45dd262e3a0d9d044e962228e93171d064987d14ea921e7d1add87c2c17e61e9b39f08288c2c461612a6a4c9c443d357549840082e242e3a0c9339448288c3c460a9d0bc99e124166217312d2485c4471321e813b24c2c841aa208b504648ea546cad5a498b2f82e0cc4920b511a5f824bac49308010f4082d041a220d411f958253470ae096b1d4a9e0c2f0930801058585c2c3e16088b0f79857cc17e61ff305c585d2c15961fab048d82a2c12961e9b0af585f6478460b1d05b2835143c8a094504d783464114a71890f409662472160a6d3c185662678ca1e6d155d85dc2e3130b890fff83084b512) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b04e587d2c10966c450bec94e54117a1ebd043c9c5a2a72b080105c485c74d3a221690fee82f742faa1e81194b835041a221ecd0b6687814119208050fa887c643d0a71690fe782f64115e3793052c87eec10ca0d8304ad92212952b2aef3f825ca563df24141142890a56861274d8be4ac3254152a08b4b64ac7e84c92a0bef06bb9a712c92b168d22ac9dae4ee2a3246b44ac200417120ab104d882524186e49150f6b85a348ab24d28bb8ac271c12b6094718a351c56938a69c4bd8ad7314fa895b15be8a832b4142e1fd704b782a3c2d8a7c14be8ac2a34bc2a0a970f9b87bbc107e1ec53e0a82e3af22b0b8905a48239c53fd491584368215462ae1e4d13748924412d55e15bd0a832c42f4e0b570beb87b14f82a1f96bd0ac7b14ff8a7215051697052e42b1de105d38239c182e7c15bd8090292b82b77a5367295f94a02a68153ff2833dc3cde0a1f2df25a05618ce0ce704f396f92a02b17970bab82b5cb7c97fe5bbf29ec04138a17af2df25df9618ee7b00abf2c345c2c6e176f04ef9ec02b7cb178924e2977942f921fc92e629f514f58a09d6aef2c30042f121f1d397291b9418221e11041483604b98a7d4505f385a34670e324722b08a0d41b8e0893069e82d6c3c0e16d4a372d7314fa8a7b01063797394611972e58b0b8c234b98a7d450fcf973962d1a4558b672c5e24152675a527d290e949aca0dad0bd68585c143e09df24e2828c4b98a7d450fcf85a34a8ca7365142892d943df216f90ba78e804185d4b65a1849fce2e6cb1f650b72857943bca550120a09a2e42e614d65b2b28345c2ede40a4b2b2c5e24938a5a252732820a4c3f20bd92e6297992c2cb0b6704b3889544ca95e65bea29819417cd4e658bc482a4c814a0825061285894b98a7d45063785a34a8ca5c65296c9f9e4e4b15c658f7c85be42c9e3a0106e7551963f760c7b053d8256c3eb60cdb04a382f1c124e2c96b032c5a34ed72344722b0964945d614fa5bdd285e22ef4b17890fd09d694d74a7ba58be487f24de496ba5a1d2976941a2e176f04ef90292874b0ce70f3793692bb4b49c52d129a7129b4b09c520525d69618ce1797063b833dc814979a5a340878843d0169a58f3887a8a934b0c7b0f138bac4b24a0bd8a0d2c5c743ffe0d7313748366c3f361ef30ff987cac175616eb0b0d836ac3e6a1e1d314082ed440ee1ddd044185a443ce974a5a0f088d9c12e60b9b0fcd857cc3fe6086b0fb58346c1b566924a052d87e45d62732505ec5bc9677b261f9049d85cec5d620bd904ad85b6c128e0d272c925cc96180271f92c928289c1a4e095b0b6d8796c3e76173b120883624948a0988ac92cd7fc3e39692585c485c743ffe09d50f768909c3c3a0db514cc8994417ea09a90568820b4137a1e42ad12c20042e3a0c95054a85a543d2a09e7056b85ebc143e169d16f889ba41b360b9b1ce887bcc2be60c150b0a825ac3ed66f0115a85ff16a38a0a2d053385c3c1a1e1e8f23e259f1613aa2650a3e2d27142d6e69c4ade2c20041712171d0649879042c820d4d05ba82f4c17ba345704a982574d30a0a4304718c1ec119169c5af4082002938b1df31db39eb82a38b162d0b4785c3c3d1e0b0f05338343c2d6e5cc521a28223cf58b168d122356b1650a27ae1218493ce2e58b3ee50b7c8243c9ff21fe53a02573161002171d2e7c9abe4434e09d50f7695de4116a0cb50b2a8795412ba0cbd1a6a87a042ea20b310ffa877943f56362120f051d161002171d045a885a43caa0cbd0f4085d4454814345bd309f5168c82794504b9835cc3eca16e50af287794950179459bb393de2b28b09533d4082572928b0a99062c83102a28b7645067885bc465f60c410fdd8582451f576458f2d85d6c12b61f5b051387c9c5a0d6a4591c492fe2948b09a118b85c91617b225850eec5891613c233daa122ccf9cf0b26080ae22c5a1c14196c458b8e87ffc197a1642aa22c27c468bd644585498307411ea0cf50b99833b2908b0b153d0289042a08b171512dd89042808b1fff05fb82bcc2c1d6f8586c68f49a9f0b1ff10fd45de161802178904a382d1c3e8e095b0fad85b6c127608bb056d826241b120cf10b7888fc29b0b0a930f2d85d6c12b61f5b04e387c9c7ca9698585388ee0a930b241130c282f8c3e2561858bc485d146d057e85840082e241b36179b042d87bcc17e60c0b0585877cc10960b311c4c85cc4f80a08c8a142cfd1415257c858bb6821442de96c8585c18d454547574858549823ec164e4800a242c59cc5f261fc2ac42c318c198a0892a442c2a4c11f60b271c4a833e2810b31bf06495fc167c0e5f0584e382f1c12b61f5b1f9255c165ef60d12b382c3234f4c147058b8e8324c1ac60b6304a987c8c12b953058f8a82a4c190a0d050b318fb6c18094d05864982c745c120d1cb282c7ffc3bee16b72c82d29e45c0169058649828cc18661674a882c2a3c1a1e1e8f05c787e3c2e1e16b705b9834b48ef1660585988bb9c42697a058f9d822ec1576095b0fad85b6c138e0b47135d5f0161aa25c058b8887a02d80b3a1f0f9d5301619e20d04ba02c7c7415260cc30f32899dc2ba6085110f38fbbc5eb60cb305dc85cf42cc616d4b7fcc229449994ff98bc487c542d4a0a290418887dc19f15bf98418828a2d7f31e7d2c7c52fe613e275f918a38796c2eb6095b0fad824ec117669f8bafcc7eec14f6095b066d87cec167669f992088362293f3168d0bf75c7e6168e2d891bbc587e63f760c7b053d8256c3eb60cdb04a382c9c178e092718088e5d41b856af98f95832ac3de60bf304f59b5e285f33e4914e69b1e2b9f30beb0ff587bcc17e616eb0fc585e6c46cd78f98f3e9cf82b1f3171d1bb39e98455ce0b1d068e89ff43de61f2b1c735bde67c924a68a7bcca144efc25ce0abbcc215413aa08b4a3bcd0c24c6117b798fb18244ab6f31fef35bcc324c8bc216eb0f79935e42d2645790af688722daf31f0d35f0535e619260d9b18bd8f76acaf308a3103b515e618da08a3116482472d2f3088f0f4782e3c3f2e) (ReplayFast.packedGroup 6 0x17ad060b8585c2fae0837067b879bc143e09df041f87b14151a49c53b2a828c4d38a168f3ef69cb943bca45ecbef6da71496ca7b150fcf85a34e6c955ed84ea9bf34116945ed8b7c87be4151a0c2f0ba792714740269c52e62831ecf28a1f5b0fcf82f1cb8f156ed8f8e87eecff720c7abd76cab5c18015aed98fb83002d5db17890549828a412ca15d306c19b582f9db1f3b045d8256c3eb61fbb0bad82d1c6d3144ed9d0087eec18f6095b0fad87cec11f6094705938301c178e776d120894db2eedb1789054987f942d4a1ea505148574c118608312ec054db6152655810f8a50db63f760c7b04ad87d6c128e3398bab6d98141001556d854685e241526606d04e282094184a08e7057382d5c3eae0c770bd7825bc2ede1eef3b2a92714d38a1ec505879d1b49aaa729506378593c2d1a0b8322ac8208c611a5f04ba36c7b842bd21f150ffd8301c12b61f5b0f2d8251c18f632fab036c30042f12422d0658836c42f620ba70bcb85d5c15ae1fd70b1b87cdc1702765524e29a7143d8a08010b8e87c7410ae0a3126aa8275c2d1a324704e38371c12b60b5b04a385dec3c0e0c87052391cb4116a0ab505ea85f543d0274ad0f7982fac1b36095d13748577485f209dd0f7c8315c17063792ba56c7ffc1616096b0b758306c8bc237e705be835cc3bca4141103b857742e620c570f0e85b5412220b8310f751cb610021f1d0fff87e542caa1e550f4085f54196a6e2d0f7982c2c2dd60c1b22f082df43bca4141045e85cc418ae09dd048882e0c193223d5169b82ee2dc5b171d0f8e82fac1b36095d1374822f485f209dd0f7c85a0c426e0c56b116d85841001422d860085e24f39a1de10608828443c2217a706338339c13ce0a17068b82a5c159209c93b2a92714d38a77ccb7e6c21b410aa7cb4bbe6c30749aaa0be70b468c91c138e0dc704ad82d6c150e164706438291cc88a1f95045a87b542c1a0a0d0fa182072f39b6c4d053387a3c151e170f0fcb949342d6e0b8f040085e24111e0d0f3b2a92714d38a1ec50518973142d1a3247188f8817c908a09c706e38256c16b60bbb047d82c9c134e1ebb0bbd8781c190e0a470b539e934d5c25ac50fb285b942bca26e920a0954041b361e0f059885cc43de60b8304888582c12d6494d0fca879542dea1e810f488b4dc16a216290f8a88d54121d494d840085c74116a0bd50bea9a7443d0215dd05ee829041a8216d5125b83532f49b16f91f728243c17060cc33962549362d6e0b8f068792714d38a7b14b626c2e24192616c5058499634155a1ead04d68205c17ae08f7060f85b7c1b262da70b7587bac2bd61ef30af987fcc2de617ab06b58786c1116171d0fff974a42f3e69c5042a8d85c2cea3abb041e8220acb1b171d064998c3414ba165d05118588c3c46085305298225c166e0d9d0f4985e4ca91a64e90436821546c2e2d9704b5835ac3bca1ef30af996bd41716170b0f759a714530d548d85c487ffc3dda09d5134b85dac3ed608eb0f79857cc17e6096b0b7585e2c3d560c6b058d8d85c3c3a0db505368994417ea08c905688790ac61b171d06499a2549c1a085d062e85ff410061e530f0b974a410be086d042a88a442cea1de505d597664bc1b1ef30b799a7129c1b0b890b8e8324c3ffe49b506e285f143f8a1f67043b836bc14920b930fc9903d4ba52086f043682154b5ea69c53afa822d43e5608ab065587bcc2be60bf30b5582a2c179617ab06b58786c3e1609eb05da8eaec557662810f3a8220c2bca1711041e830f41a9a160506b85d7d610020bd50bea87a042e2266f52f7a82ad43e5608ab0f79857cc2d563996af7ac5c743ffe1ddd04ae8ead416f966f59fa682dd43bca3420ad7ac5c743ffe16f30ef987bcc17e61f2b05d5825ac2dd6161b04d587874c5020bb50f3a8324411061ddd041e87cd4159a3616a07ac7bb413aa7375042a8909c2dd609eb0f7982fcc2de60cab34e2822d296eb1e4106b85cdd63ffe086f3fda919d43e560cab0f7982fcc2de616ab0fd58246c3e1609eb06da877d41a3a0bf506218779419a276d90f218293c117a2ca515ca8c2328ceb0801045a832d42caa1e55243a87a042ea27475194c82cc43c161de538705d1d616161f0b0f7982fcc2d561fab06da91d1290eb171d04058d35418160cbd38805fed62e3a1fff0fd09a7142de609f30ef98d3543de615f305f98310c119616eb0b0d821ac13562ca5068e836d4149e1de505fa858c41a721639061e87c0a936b080105c49cad417c20811375a974a43bcd6eb58436821543cea0bab0bd587bcc2be60d9b0f7589ba4557572b5a4e29d9543dea5d293c9a5f2d61002171d064987ffc748e1eed04ea85bac3dd657610f9a87bcc2be61fab0bb58246c19360d9b052585eac1ad61f1b052d89ba4b78a1e810b1082884105a1ff50b5982af43c86095304ae8338c2d461ddd06d28c2645f6d7935840085c7495aa6c9504368215414c245d534e282fa410321e9d0bce9b0d43de6096b0b7585c6c8bc21e1d06b990694159a2077248a9a6942c996c3585c48324c3ffe0b8b0b558366c176a26e91073927847e9a26910f7582fcc2be6168b0be582dac143617ab0f0d82df43cea08830f9a858c41122690505e9823245b2e0d4d0af687b341ae22fb705b2858128bab08010b8e87ffc152a169d05ce87cd416fa0c1b2a408286abdab26e924f05bb5610020c4b0b75917843c3a0d730b7290694f34a2076a56ad455410020b890518935541aee4155394a83224611a0d4f0f2d8356c2eb6095b05ad87d6c3ff609c7067d822ec3e4e7d550b7c90a543eca16e50af289ba4aa02085b059885cc418160b510fa88212c570d7d55b8b487f3c1686317ca6aac5c743ffe08553d8a82ad43d3a179d05be8306cbcc20a1aa8aac2004f92a171ca0aac35dce52a0d4f332a85be4b4a976558f958a79450a16655b8b487f3c16867e68ad2ac5c74d5c2429504b987d942dca15e51374954041b360b9b0bcd87e6c10b60b310b9887bcc2be60bf30ff98302c12a20dcb04b585b2c1056))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3134e296e74129e0b8321118208c59b61de50b7c8271c122278590be78256c12620cc30543825442c19732385189548aa6470801047f87dfc2efe17bf05df85f5450597523842a98a02aa474c230b169b40c17e61df30ff59c48a92475cc5245e5c48e2f120a93060e9088c2df217cf066187f0c138e0bc704ad87d6c150e16470f13830342c1a1f1306398f2828447535d0bf790be4fcf262b8a611da7143be60bf30bcd89ba42c5a49e0ac11c7c7415266f43046e82ff4140616030f0185b4c3da60917058b828dc3c6e1ef705b78347c3dbe0b3f05ae82d4c3ea60cc536e1857f4131d6dc3a161830b43e5a172d0faf82a34938a765534e28263c9aaa6911062f8370c2d1a09c706e382f1c12b60b5b0fad8796c3c0e0c870523831ec611a2fdb2d7682f62858748c338618370c138e0bc704ad87d6c3cb61f3b0413834ec3c4e4984a461d430ce18717f904c75430e1b8609c704ad8796c611a098eb7a1c24d4ca854f4385ec964943bb1574385ec877648e870c591f4a5ed0e3f7621153eb05ad0e1002164104a0879d2a6870c8d06bb58d0e2df21ef930b25f50e12e60d730fb285b943bca550125405950e873a162d30a15e50e3c7a0dc2aca1c7c74786a0a92a4a1c2e9412a571438452827c42e096143bc8187e84d4860b15048a85fe42f1e168f05878599c10ae739d06475a90e15265c43066982b7c2f1e15fd0b6293ef2b8875843065882d5c2fae15d70fcb857f42d8a6680ac21d2e0ca3060cad060b8585c106e0cf70f378287c13be083f0b47857f42d8a69c5338287e7c2d1a7158a5c1c271411ce0ae70fab831dc2f5e096f0bb787bbc2cde0b0f0afe85b142e5a333f34e299c142d1a0c6ea8c1d6a0c2bfa490119bc8b5e42cce0b470fad822ec3d8a172d12088f022b50778833e4185b14d9060ba7056b87f5c89057c83854782a34e1056c838b6299a043fde17e706af9120e151a6702bc41c2a5c3e6e0cdf228182e3ae1074d03378187784174e17e722818299ade071ec533818215ccd020c8eb381d0c0cd60666810ff392c0ad6074b9d0eeb52c0ef75256410baf93e04d3894303867385d5cac820a6eb681c5e6cbda94d0384f382b5c3fde170f2281c5b14ac817903bf018279c15ae17af050f82a7c3fde58030b875f80ef4060cb10bd382d5c2fae17370aeb9600c3f2d7a03be018308c152e1f370f77820fc19be580305c75f00ee0066ffd04e28339c2eae1e6f0b77829bc1a1e58038afe85b142ff25640b801c2e9c182e0c97053385fe4151a7914b7fec2a4c14620a8d348887b1486ba72fd064785ddc2ebe0d5f0eeb87f9c2cde0adf19bc9f054ba520b9f23208eaecf8ba0b4f0417913b41986308d06448796c1ab6175b26c28ae5412b60b5b0fad8354c63a61ffb067d822ec3e4e3174b97ed41f42f1e1e8f05878599c10ae0a8f0b5b85cb4e2fa1e7d0bbe82bf49202094706a382d1c2e8e1f4711c48256c16b61f5b066d85b6c127616bb0ffd82e1c154e0cfb06d3822ec12f61f2706c382b6c48224101048785be48afa4a1139f0515f6e7c226e93f428223c2d1a6c84b8becccfc604a687d0f7a85a34111e7a6123208dd9cf8ba535d0487877942eca0cc31856927842dd61eeb05f987bcc2be60b8b0b2585aac2f560bb52fee8b764a87a0dc2b43ec783cd2f217b535ae541f62bfa4fbd3ede8285c3fae096f2b2053ef63e3a0a9304918348c15a61697045b85c4c2e5a0a27121c8256c3cb6308cbedec30042f1270bd311e830441422161104148319c1a2e172d245e93af412ce1ef920a08f924539a43092b3c53af678be168d05f39e9848c8237673e2e94d7416ce1de5112a8330c93c230ad16ec82fcc2dd61eeb06e187bcc2be616ab0bd582ed4a87948bd90d397d72e17b0c010bc4836c417621fb10be485e5c2c6e0b81066485cb4c3f22207259e85a3413ad4b3d8bda9190475767c5d062b8595cd27a094710088256c3d06160705c38311c15aa3108b49ecf4245bb21689060a87c741986252506e1827741b060a5904ec822e4a1027485067d8256c16b61607056a8a252c47b5c3d361e85dbcac815c3d863b9eea2d87b5b5d266e92774ac81543d840085c743e3a0d030f4182774117a095d10b4831542faa5c0504ba57f7610020c0105c48251c1a8e0b470fa38256c16b61f5b0b6d8271c19f6097b0f9382b6c1b8639b50681831045d4e0a41046487a042bda0d5127c2527762f120a930412830942c4a16c906378c23419c246411d5d9f1743cb60d5b0b278373c12b60b5b0eed82dec19f60a510b5c87d64a1014cdd8bda9ad74ac82164f0b968c23417061e5b056d8256c2db609c7051387d1c4a215f5db62087bb43eca16e50af287794aec226a53ab656d762e5a3d3eb5aec7be4b73a4141218454d76def27e85137450d762f120a93065682eb42f5a1617041b833dc13be0c3f05af85a3c2bfa71590b9685a343f3e7a6123208dd9c7576174f2bce8cd944aea1f130fd197174128e095b0fdd8e804185e7c5d8b7c8a17ab8bb08010b8e87c74934a3e1104ee87d6c117a087d0f43825741a1a0c5504a882cc412621de50b888d6b46d2e1e80abcecc2343cb6095b051396212b73b1ef920a090be2973b172d27d25ce762e5a3bc51e0492402873b1f1d054982134e93a0c2304918348c192e17370ffb85bbc153e1fdf069f824b4e23a178f0afe85b142ff2171305468789c938a1f5b05e39ec543cbe168d041187f0c17060cc30b67834bc76ca414121225d276cc3a1e7d0afe92404128e095b04e38343c171e1f973b8e582763e560cab0f7982fcc1b3609eb185f5dc7614ce1e8f288e82be43bca0a8f049685c3cda39731d85f587fac3de60bf30b7587e2c5e2d6d1d8b5b9c474151a6bf91f728223c2df20b830b468b10c121d711d854691c52a23b170f054785adcfc3b092d2f0ec2a34938a76553b0eda714d5c1561d85469f842cc3b541d057c85fe4125a0d0f0fcb82e3c14ce0a8f0f4782a34938a16b70b879a714fc21541d8bc482a4cb62a0c2d2ab6832b41b5a) (ReplayFast.packedGroup 6 0xab50bea8273418ea2202ab45c7e84d38a16f3040587bcc18161f2b054d8206c6bde588b048987914c116172f16779b9cc2e2a0c150b0a8ab32b117171d05b18273412ba0c550f9a5822e3c8a6c730b975fc2e2e3a1eed04ea834742dd609eb0f7982fcc14d6176b05f5832ac6bde1f35042a831542f1a6a8104ae5b42eafe64df2a685c5c7419260c2305118588c18a60a530f77820fc171e17f9056294584b4163c230b0987b943c8a1e7d3905826bcf4171fa136395682e17120a9b1e5187a6ae41742893f545482e2dd61ef30b7982facd38a23fcb605cb69cbb425e0d0b755502e3f763e1521b65102eddaa4aa2bc05d178c147d580ba2f185afad01745e30b9f5202ebb26163eb805d178c2c7d500ba2f185fe43f1d400b8f8c9dccaffe70c010f2d82b1c188209590b3e55fce111a6e3304749e984c4595bf384628f822d7e70c0104a387d1c12b616db0fdd82b6c3bb2494505ec537ce111a6e332399943ccb3e67a612b79567ce15ca09e514c882e2c3f161ef305f982a6c18b61feb2f399dbce6bde0912ab79d2784615a354d1f4199acc17e616eb0f758d7bc11ca1e4504c5859ac11d61ef30af985e342d5617ab052d909cc176a5e7331b98584aa1e70801043682154ecaa537318568d534f4c216eb0f758d7bc3de615f30f9a85aac2f565272a9b9c2794c6656373840082e242e3a71730b10828241b521e8106e68590412820bd504ba820f412b97173840085f343f9a2a890f109e0cabce750b30b8e5b9ce13e2567316779b1caace7178905498251c168e4ab304ad87d6c2cc62282a939c27543c424432a139c5c74d50260b3134b5b1ce18021789060e8bc0cac6626790fdd821ec18f60a7b04ad82d6c3eb60cdb0f2d87cec15f60b270afd8301c108e5905120898614115a09f105448782412120a2906208329415325304a6d9c2cb4d48975b386008776417b269b30b2c82a64500169b3b92287c7293672f032b1987eec18f6095b0fad8796c164e0bc72c828c522ad671e2d271959ace6a9a3e831af796ace12264705068952ace1802178904a382d1c3e8e095b0fad85b6c127609fb045d82b6c15121e090484828a418820a9918c1542ce16c660b384ae8324c1ac6470504a982c0c666977339acf82f64b20a436ca399c366c10b61ef3060585bac10962991185658cce3ed20ae514c882e2c3f161ef305f985bac15360c5b0ff5821b4e26665790b0e5c4ce2e3a0c930f098344c157a0d632ca25b8ce111a6632a719c2234e8657633a5ba82002ac672d850f8e598ced46629912c7c8d5346bdd6a338b8e82e2c3f161ef305f987cac3be61feb18168d7bc8cc17433867499c14d38a217ca219c2ed4f0676b430f40560ce17e61feb1af7520ce3ffe0abf0f628c7e4db254033a2f187cfaffa70af10f788e67adfa745e304cb53f4edb264192bbe9d178c3d7d57d38f328cdeacfa7171d064982d8c6af55bd38fff91b4c2e2d4bd38b8e89eb4f3a60d13048982d8c8e0a095d06cd83154107a1ef305d5825d2f3a70c93054d8a6b43d3549d386498244c15361e9b0f7982fcc2ed60d9b04f585f344d5a0b1cb369d13a4648d46d3a2f187a5af5a74d05048956b4e2fc66e5334a99dd4c18021f1d05499764c18320a190fae87adc13b21fbb063d829ec12b61f5b066d8209c164e0bc7049390a143f861f13043982f8aeea70c010f8e9764c3bd20c19050c8219c172e0a7704bb82bdc13ee080f0fbb833a4151a49c50f5b9a714f62a09d93b5c82ddad2a70c010f8e833a48bc60c190f0c828b4a88a1f76b729c2c34bb260c010f8e877a418320a190b0c8219c172e0a7704bb82bdc13ee080f0fae858b43d6e09d90fdd829ec12b60cdb041382c9c124e08930f89833a4da060bf30ef99a7142d1a0b773d8a94d743eee16f9214282e8c2f6e0be30f329d212c7270b0d04468a47c16ed5d9386749178adb271fff22f18227cf32555938efc9164acb2709f91fff5164e4d321dd8bcc9c7ffc3d8a0d8f3cc09864c9fc22bf8b0c9de04c3e3941938fff8237c3ffe1ec536f19924c182a161512089bc04559a1f3b045d8256c3eb61fbb0bad9d24c9926308d06c75324e3ffe5de2ba49c7c743ffe4412b249c7ffc145a69133c89877941b1e1ef90b7c8333c3c5e57130f3e82a34938a7713b4e29cf82ae2743131d00826243f760a7b39f18256c19b60b2704938b41a8627093b059d85cec12b60cdb0b6d8251c14f60d2727a15e44ed0261e7d3f0e5a44e3f421fff06c78c2343cb6175b056d82a3412b61f5b0b6d92714ecaa6d03051387c9c3e8e0bf30ff5973843cfa2d06a109c20042e3a1fff0fee82df416320bd50ba0822d288270d8f3c09c33f413fa09dcb409c7ffcafc6093b059d85cec12b60cdb0b6d8251c14f60d272ef155f8e1b120989060085e243ffe0d8f28a29cf8e180209471db88256c13426660aef1d3d0c1b1d6de3857c828b4151a49c532f1da714ac3945e3860087c7415e65823044a826541b2a0b950bca87b9c2bce0cd70b6b879dc175e1faf0b0f8787c163e171f0b4f87a7c151a7ce32171c5fe43e1d7ce3a4d19338c2bfa1f0ea671d27e43dea63a30f62858b48c827a61063f9b40cd38a0bf33d8a94d7475767c5d0b358207c2f1a1de50bb283394129e17cf043f8c2b4b1f20cc30b7587bac3de615f30ba585aac12360d9b0bd58296c2fb20bb50fdf92e8c14fe17ff05ff877fc2bfe09ff0f7f85bfc15fe0cff35d1835fc3cfe097f06df859fc84c60a2727348789a84c725750f8985c8c1746096338318256c138e0dc306818ccd45d4e26fd141d5c18e2e3a0c93054982a1c164e15d30559831cc12a60d0d199a879e4bdea1ebd04df5ae8ea6460b7ea5d1c5c743ffe0cbd04a158e8e185a4f8134e285cb4f62a081ea6d1c24b4938a69c52e625968e2c5a6d0305f9877ccd38a4922a4d1c7c3c2bfa16c53991830b49f02172d040f9d954da060bf30ff59e28cf54708552af69a71495475ce127bc822d44dd20bd506cd87e6cbdea1ef30ff982eac2dd60dab3a915e28e2fde)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x727b167787bf411fa094705a38256c3eb60b7b045d825ec3e4e168d13178d2fc7a6e0851061c87a94d5da2acca8bdc7c64dac208a50f6c830e42cf22acca73dc2fcc93c1767ba8ad9178c2d7e6a7b3d3dc79f4ff7673e0b53dd49ec3f42727b8b4692a52a4f74309217c589ee16e61f650b72857943bca515b22f185afc4d4a550134e2939e41706707aa43dd6384b901707bb4e285cc41222168d13175feeed38a5fbb8b79877cc3de60bf30b7587e2c662d47bb8b8e8324c3f3a0c5d0bfe87ff418060c9d04c99a02c16e60d2d0f4785fe4e17616f90f7c828bc3e9e0b8305628d2fc5c020b270f938256c3eb61fbb0bad82d1c611a2cef1b4c51aee3e5616eb054d82ad4163a0a4d068954aee8576308d227650aee15261e5b0bad8256c3eb609c70f938370c118617430ae98ef4c3d4a3432b85dd76643f4269c5053085bcc3be61ef305f982b142c160b0b046582cac3e5616eb0b8d82a6c3f160d1d058e908ec5c02753b0b46978eaea770b890f3e964ec3e9e39591920564ee17120a39170a8232414da0d550f9a8273464055e3b8f8e9ed0c3bb20bd905cc928ec3e9e0b83165287ef477a54a3b9cac894ec145e6bf313f7508ee164e1f2704ad87d6c3f76175b05a38b3bc65f5443bac1d82b143d1d583b8674878b43d1e17f9376d87b94111a5a0b0b7c87be4145e1f4f06619daac3cfa2cef04898251c1a8e0b470fa387d8c12b60b5b0fad85b6c2d5e1fbb0ffd833ec11761f27056d8219410b25f8112088b804611a1f150b9c87b62ddb70b89049a82234ba1269c50b79877cc3de60bf305d585bac3f162ea71bcb50b6e2c5a5cdabe6dd178c3bdd5cdb84009136c19020a81326d5536e8bc60cb6b26dc3234eed544db8fff94d6c195a0817050b87f5c11ee0af704b78307c2c3e1edf0eef87f7cf01617e30f2282a3c195e17f921ad82234cc55535b86469756ac6b71fff2cb550d6e13c21dfd24d95756e126a729b22ad9796c10ee0daf3bb55156e3ffe515b3bb5825dc3e3e715ba2f18267aa2b71fff0ef4877dc8bc60a0eaf2dc7ffc2fc609450f22885f43f42779b322d9ddac3bd20c670bcb831dc3cee0cf70f7b877dc3fee16b70bbb93e6c3f6d645b8fff8225413ce0ad704bb85ebc143e0d1f0f8f82a7c3fde170f0f9793e6e2ff26d2abbcdc20042e3a2abb042a85bac13d615eb0f7982fcc3fe61ecb065587a6c11161ff92ccd9ddac152a1e950f9a8284c5b2d599b840085c743ffe16810ef482fa42fd21fe90fd38319c2f2e0c770f3b833dc3dee1df70ffb878041a02429ab94dc5c7414ba165d3bb550a6e615a4733368185bac3dd60bf30f79857cc2d16098b0be5830ac2cd608eb044d82e2c14960ccb3a0d821349a365ceb368d879f4a6361fb705a295bac2d6e0935363954c6e19261f630f0985a1411464942b68dc8dec19254d1b8522879142d6e1fb70bfc95bacac361dfd17819d6cc3f760c7b04ad87d6c3cb60b2705e3994146291561b860e9b1cc59de094705a387d1c12b61f5b0b6d824ec3f0e08bb056d822b448226184ba0dc5ddc2f1a0b09300d829143c8a16b70fdb85fe4add671eab00dd73ac2d6e0ac5064995bacf3d660eb31f583494124a0953103b8358c1b9a0913059a898f2c7d70b890649828142c0a0b71065187e2412a60a0904f68f1b2f3d71f713375987ac3f6e71ebb695877f49b6561eb85c487d8c130a080939d0823242cda2de4ab75c7e8442f966eb8649923ac1ac61f6304a987edc3fa60d130f3e824d4f416263cae75c2be417f215f904db82edc192216390698835943ea23e7aa475c324c3c261fd339d0583ae19261f630f0985a1419464942a7b5c7d8c1309776b840082e24126a556b05f085f8410220b490ba48219c112e5bd313d6902146bde4bd30f72834c2aad71fff3e559c5acfcd6596b853b823bc8bc615eeb8b5c30043ffe084137e987c5afcd71fff323582e5c2cee0af70b7b857dc17ee080f06078583c3d6e40451aa69e9842bfa17f90b628d6b4b5a67aa30b9687ddac8d71fff34358227c8bc60d9eb435c7ffcfb5608bf065f824dc1a6e0cef0eef82f7c127e0abf06c78d534f4c235ad3d519aeae3ffe08df0b9693f4c906676811b3b5f6aeefa6780b22f19602c8066500b065b87e3c156e163f0ef79e9848c820ac534e29afe4f8ba3a99059787b3ced5720fd1d009f3b43f760c7b12088256c3eb608fb05938301c178e397cbe55c200417121fff0bf1944ac19620ab10b58826c412920d490bd382e5c16ae0cd70beb828dc126e0b370b9b87e5c62ae17f90aeb8d6b4f3a627ad1af782b14f2561e450f2b9b4ac3f424260b695db9ccd8e61715060a85854559a2ceebc95d274c1a26588b23828ca141a39512baf15829dc15ee080f3685578ae3ffe662b045f823bc3bbe7432b315db0ac9456175705d782dbca8554a2bbe159b02cda161f37059f9342af857161f0b4f9b42ad8570ce7050b82a5cda15542b85c48324c9a166c0b3685827141b8a0bc50fe2879bc2dde16490fc98343c2ff27f0b29058aaec1a3a0b1d053787eb4158a568b232587bcc15960beb1af79eb2c59de0b470fa387d6c2db608bb056d89044611a61cb0f2291b2ac397171d1c6682574605a0aab0ff98266c12261f632365db9cc2e5d7acb8b8e9532c611a608b1c6682574605a0cab05f987c2c3c563a9921c58293aa997171d0f2d8356c2eb608db056d8256c16b61f5b066d85b6c3ff60b8704e3833ec11761f2706c387d1c48222e010fc69e52c719a095d1816832ac17e61f0b0f158ea642fca0a4f0b7c8a5f4139d794b8f8e87b943c8a172f04f89708417321e59042c82774139e1e63043c8333418867942a325c20043ffe0b0b051587cac75320a4f3f45879f46bde097d0bf5857cc169616cb068d8590c8716308d0f2d8356c2eb6095b05ad87d6c3ff609c7067d822ec3e4e241117008a5f4139e16f9043c831e42fca0d210f2287e628717608b3e7685f94482216f904e78330c74021fbb063d8256c3eb608fb05938301c178e2e0118be5fa2e196a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b70b3993b5c18fa1de2b6ebc2a4ceeae66d70b3287c549dae1f59052c9e35c3d720bb90f19825e42eea15d30fd9878d41a194ed784ec833e415863d00b36bd0b5c2f1146d78bc482a4ce1ae15d30f529dd5cf9ae1665216bd9d5c14517cd7854987c543c6678d704ec833e416f21f391ebb5e35e3e3a1f59052c8d81413b970d7854985b0c3cca6b570f0a87ecc8eae4f57867c9dd5e10626ba133abdff4c695547578fac82964da2e1eb8b5abc5e243e2a16a505149ae843fda0cf90486829643c694d578f8e82a4c2f061f8304ee8574c15860a590f328f5d2e2af17f9268b9d95c98ae0cad050b87f5c3fbe7a56bb2bc339c2eae1e6f0b779e95e611a5a578f2d85d6c15b6095b0fad85b6c138e1f270fa38b8047c094c57b1209e15c1a2e1637069f9685af0af0c010bc482a4ceb2e0c110508858443c220c29063385a5c2d1a47790f7287be42df2409704b382d9c3fce0b8314fb8a0d4aab254590faa82db43cca3efabacbd165c2f2e1ff72d0b5165e13c2168d3b4b9685c611a1e5b04ad91de4138e1ef90b7c85b3cb8f20d2ebb4bc30042f121fc9045b87e048ef21ee50f7c85be418ae165705c19502c19863a3515e18271c1b8e095b05ad8241c150e0827059385dec5c021f192f8b5025ea40e731d1af757c5e3e3a0a93275c8216414b2095704ee85774449a0d1d0b769745c3fca1ea50ae98778c89095d179a929b45e3cf22a4ea68bc2c5c3c6e308d0f2d8256c138e168d15815a45e15b20d2d37198317c611a168d0f2d8256c8ef20b7b04e387be42f8608cf0f0a8d492b42f4de7063b85ebc2ede1eef3e6d82dcc9fce4417167787d1c1a5a16db24c099f9a882f57e70fd0834b4611a1e5b04ad91de4138e1ef90b7c8593cb8f20dcea7f3c31bcefcf1e2d3bb555f9e3c5a67e785629e9ecbf767e6734e28593c170647790b7c971941b9e0c7b195c8e8d29bcf178905499d89c1b5a0bad0bd6833dc143e09df041f87b241b9208d3380585f8c16e61e2d3733879f43bfa2cef047e9769c128e0d4705a387d1c12b60b5b0fad85b6c3bb6083b049d8221c3fb60cfb0bfd85a1c184e097b056d82b14611a168d3eb393d9cdecf5e873b8953d9e18021ee50f2297874155e0b5f04f88235418821659048482a24182a261ebeb3c30043eea08f505c187b0c2e9e083920b387914155e5f8124938314413020c310f065059ebd0e7e678f7c9799ed38a4778b733c2b14126a5da70b4690e9c3f42308d06b087b843cb60d5b0bad82b6c12b60b5b0fad85b6c3f76088704e387f6c19f6168704bd87d1c8f4e0b5f203385a0c45c540678f8e82774ad4e0b430fe187834142a2735061851e9ef5c22851394a90a542e9e16f905c18e8d4185d43a7ae939b69c16bd5da7aab587e7adb4f1f1d3d538796c1ab60adb04ad82d6c2db61fbb044385a1c3e8e0bd90eec9ba9cad4e09dcb753c7c742d06173d0fba55a9e3e3a0b43053e83032f54f0c010f8e90c9c3f76087b063d8256c16b61f5b0bed82a1c128e0bdb0643830ecadda0a150b8a9ebb4de4e08d50faa8310413ba163505a183032de4f0c010f8e87dd411ea0b830b418270c18a209dd0f068260413827361061850c9e17b24d270eec5749ef5c2285138935349e180232fb054c8ea1c1a8e0c4105ad87a84b88949278af49ebb2e24f6d0305f987fac6bde7e27b4e297382bc4f0ce53b198b17c1ae17627840085c74ea8e0c95054a85a543d2a1e5d048f8327c16020b9d38ad82dcc904e1dfd0b169ef1c158a6b790ff782cb4e3f22954a413c2c24158a17e305b9834b4f78e77c70f3e947843e6977c7a56382fbcd6f25bc70ff75ef1e3f423468ade3db40c17e60c2b2d63830042d1a3d9f190f8817c4822777b170082c9c3e4e55471b308256c3eb60bcf062087eec168e1ef105ec877646c8e313705cc87cbc17e21f6306d283612b58f1e45322d5ab1eb20a777aa563c5ed4e28e0c930fff885f4da0630ad05f985bac3dd61deb047587bcc2be60c0b0ba587eac12364d790bd5834ac2d26166d29a3859d43cea2a950b2185c0c3c6208913b5585f6444760bcea9a3c9a5ccf8a373f26bc887f43f72690510585d51e2c5a5e46aaa3c2c9c3e4e095b0fad87eec2eb60b4732c95c51e148a42daa8a3c2b14828d61479bda9be12828f3d9f2c829e262bc8f093512df9e61ccc8e0ac521235991e2e3a0c93062e85ff41006680b05b9910ec8f76085ea123dfa1cc08e097306b982dcc3eca16e50af287794a2b645e32a8089a9412be69c525405811edf0e515b22f19f6ac12bd6f87840085c742fc6438705f485fa43fd208190f00834041aee3e83232090a6a870f776b3e449feecfd5216f90f7c87f3c1a9e78f93b555e61e2e3a0c930b2e8214cb0160b733f439f2ac2cbd7e878bda9ca1abd0f16f30ef98202c3de60bf3060585bac1536179b040d8d7bcbef57287858482b14f912487b313d9dfec3dca588722f185be43df20b2f165f87b3ab10f17e306969ffec860e77073f838d7bcae0d7f078b7c87be4176e630704db5dc1e9cf61feaab83dcc1c7ee61ef920c09b4acdef67b7906275cc1e2df21ef9350358c1e170652baa183c79f459de1efd04a382d1c2e8e1f4704ad87d6c19b616db0fdd82dec13f60aa7045d825ec3df60adb12088c2342df21ef936039a81c136e0b8328bd5a81ea40e0b4f165f820baa40f28513d709a7148d7625832e705b01edef60d130b918a87cdce609f1060287c142e0a7143054c87f9476ca594324305ffee2df21ef904978b2fc159d77fb8b8e8324c2c5a577b3f7d85974144616230f119602c2fc67ea90fd082984d38a16f30f798322c12d60a9b1e118584c128a1e450b9a826bc617671eb066f5fbee183a48fb28ad913642fc61fa13bbd879f459de094705a38256c3eb61f87045d89044a9f61e450fdb933eeef0a74fbb739822b2a9f70c1d3bc2822b4dce66f7b3dbc87eda91f77f7b22f187b3cf4f67fbb35ae5fdeeff767ea8afbddeb4c1a256f7b854d9b2043d35777b8b4699b4aaef70b833b3d9faa43f42) (ReplayFast.packedGroup 6 0x5fbb3f339799cfa3e08cf0b7c9347c2c5d7d1fb4e29e3e2ba3f17153602890429a3f0c0115818271c178e095b0fad8796c18f62eb123a182f62a23f0ac504c75847ebc3e411f8f729f87eff764778af0fdd87c53725fbb3f335d87ec83e1e7d37b35987e165a5bf2a30fc30043e3a506f320f877a418320a190b3b825dc2dee541f0f5b85a34a11e15d8aa0fdddac16ed641f860087c74c3de089504ca82e542bce0cd70b6b879dc3f5e161f0f0f95fbceed617eeabf7c5a34bd0e1f0f3df7c2b14d38a40973f3391de4103e094f0b7c9423c170617cf05ec8b36c746a0ab904e38256c3e760b2712088b8045faa7560b0f7c30042f126cef0608828442c220829061485e9c18ce09e7050b90adc2cce168d2f439a7148ef20ac5284798d0ad9df17892db7832c42f921fc90bcb82b5c3fae08572f4382b1481de60efbbb58275a81df69c53f3391de418ae16f90b469423c17061657217b89952b6df536f05ab825bcb42e0b0ea9b7db5bc195a17d726f385a3abadf09eb178b5b5be82de556f3ab7d21bc2e1d556faa3785adca4de17b50fcb97a1c812e7e6704628996c3c1d416f847b8307c118a626f218782a3aecdf08010b8e85ed4eed63e83232082064b3354a6f86c68f554d4f1526fbbb58223ac4df776b0bcf509be196a0ab504898344c1b7a0a3d179d551be1002762706409a1bc2f6a442eb437dddac3dad486f846b8307c9bcd506f840082e242e0208810ef085d24174e0867047387b9c182e54770bda8299c975f0b89064982b14a15e0dc505e287d9c10ee0daf355790c3c3cfa1dfd167782d1cdd5e1f5b0f7c85be43e4e0a4f04e78b804597d6eaf93f585f9414561e2b0f7982fcc2de60cab3b0e5aabe3c8a172f060e85a34643e552f0efe8b3bc128e0b470fa38256c3eb616db0fc3822ec15b624113a7d98612a15f080105c49685c17c217e10ff09a4bc3dca0b650472879141a621767058585c2c3de615f305658332c2d1a38b732978af0c59de552fa8479d6caca5f0d0305c18ddec3ccd592f8fd09583ad25f168d2097834c4cc5e1e7d3847504be3df216f929178799c1ace171528228b2facc5f0b0b0f858222c3de60bf30ff98366c831d522f8f7c85be43cce0d6705c1822943e32400b0661823f44185442f840082e2415261fff060e8320415020cb10b5887ac43c92094906a482d5c2fae0c37051b824dc2e6e1601048082124ce9e1fa1056290c3c3cfa1dfd0f7e823f459de094706a382d1c12b60b5b0fad87e1c154e0c2706d3822ec3e4e2411170093e3c819e0d1d058e85bb4ef0a44cf0f7987f2c115a2a1f36958574c62b61e570ef1859cc3ec609a50f425133e19260ceb054d8344c122617d306b682a8ccfa540cf8b75827ac3de60bf305f58366c3d365ab2b3a7c2b14911e1e7d0efe823f459de094706a382d1c3e8e095b05ad87d6c2db61fbb0ffd87e1c19f61687045d825ec3e4e0adb12088b804611a678f0b4693e3cd51e1ef3048582fac1b365ab30b4d87a6c133615f305f987fcc3c161f0b04f582aac1a3a0b1d065a82ad42dda2da30fd687b543f2a09110f489bda43df21f4305988254412194f8f860e8791499f61e56b3c7c5c74951e1ed936c7879143cae6e730aeb9bb84c13a0ab51cc18925adb1f6a8f0f7982fac1b365e8f052b85be419a20b310f858222c17e61ff320c7c7a6c2bd65f7aaf47c2a4cb566570f0ee98574c3cca57d30f8a85ce410716a8fba478324a951f0c9305cc9b43c14ae08590f2b87914d11e1ef33a47c33ac2dd60a9b235d82c744c120d12b447c7f2c9ed5488fbd2b90c3ae11f3d9f35635423e3f763e153b5c5023e3f760c7b04ad87d6c164e0bc73e8755c3e1536169b0f4d87bcc2be60bf306cd82bac13d630bf183550c3eb4ae6ac6be87cb804ba1f168d148f5b43e2df20cd1059882c2c3e16088b0f7982fcc3fe60acb06cd832ac3d3615eb065a83474bef609f505b2829e2ac1f0c930fff9703c18460c5305298225c152e1f37059f822fc2ff25a16ae07c7ffc90ee1e7d0b6c82364c2ee0d2d30078339c2eae0b6f047785bbceaed600f8fff98904afee17170efb8777c3c7e73e0abfbdafdc93ee08e70fab827bcdaed6bf7860085e243bc20a110b088319c142e0d17058b85a5c59de0d4705ad91de419f616f910ed82d9a93ef41f705d38245c192e7576a0fbc5e24f9ee1fc90bcb87f5c2c6e1e37045b8b3bc2d1a47790f7c85be418ae165705c190bde19862bc2be7bc2a4cdaee0cd30ffb87f7c1a7e168d06b083384611a1e5b06ad85d6c8ef2095b05ad87d6c3dca1ef90b7c85aec138e0cfb045d9481c2d9e0d2f120882b7c17060cc30be1828543c2a4f56b6bbd95dc3dbe757796779a6043e8d65778f8e82a4cb42e0bfd05018580c12061ef7348b585de856e55b7223b878b419261fff3120824d4c4ee0bfd0b298785c2c6e09df0f1f834fccc8d6277aedb951dc98c276b72cdb85e5ccc5609d6aa3bc20043e0279b6a23bc7ffc11de1dfd0f169eada90ef1fff265b90adcab6e77b70bab823bc2dde17f92cdb5dedeb76e1797056b858dcefce09d6addbc78b4e8c24c6131209dadc2ff259b7069f976de192e1ff70fef9b8cc3cbd55b7863b85ebc2ede4fe6bcdbdddac3bcd59b784f0878b4f56e62413a3093184ed6e52b705fe87bdcad660c5ebb5bc7ffc3bee1e3f2b598297af56f1f67043b836bc1ade7cab043754adee8c24c6126f350ade18ce09e7068b9df9c17cd4cb7aa5b878b4de6d54b78fff8271411ce0ae70fab831dc2f5e096f0bb787dbc19de09ef0bfc9105ade6f1fff259b87784174e0c17048b85c5c192e17f93d2b52cde3ffe7157065f87c5c1a6e1df7047787c7c3bbe0bdf0f1f824fcb26e0af923bc564de2f121f1d054987ffc158a09e106b083384611a1e5b06ad85d6c15b6477904ad82d6c3eb616db0f7287be42df216bb0fdd82dec3ff608870463836ec19f60d070b438309c1b4e08bb0f9387d1c812e0ccf0f178904411be4d57236b9b75c3c2a1fe50f5285a942ba60a2935d085b0c3fda)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8f66a0c5fe4eebd8d41fca0b5504196eb940eaa0ee5042f4e0cd7059b87b5c151ab380fca0c5ed4e28db941c4a08239c18ee17af0f7799d7cf9b58941c8a09c5ac86fe1f3f28bf645062e3aee41052e8225c152e1f370b4f82cfcc0fe0b8ef720c20052c8208810ef082e9c3dce091731df659078c821ef7068f99d7b8c8392410586ba9042ff2170f0b5b99d7bd483f241044a8279c15ae756ef920dd9bc2d1a0d7733af64907d882675f063385e5c3cee16b70bfc9d89cdfbe5342f620c225413ce0ad70b8785fe4b37e7626ea20c77a410ce0b9704bb827dc101e675f0b076e10618021f1d0bf19456c86fe45e3060c82864172e167704bb827dc2bee080f7fc06010685b60b76ffc0c24d4bc3a0a8d0f3e87adcfafe17f9204782763ef030ce9040087ffd27020c81054085e9c172e0cd7061b824dc166e54db0bf182a34d0de17b559c0c7e5c2ff2442ec9c0c7ffcb27ed581044b82a5c3e6e080f0f7785a7c167e08bf0546ad605eb0317f905c76d6069bce0b8eeac0c7ffd93021de90fd38319c2f2e0c770f3b87bdc3bee16b70bfc99f7b93031fff213f9c5ac86fe6cff069b82fdc19de1f1f044f82f7c3c7e093f055fbb404161a49c53c2c8a1443d8a1fff06c791784da0616eb0f7582fcc3de615f305b5823ac3fd60b8b048d8366c3c161e1b052d9a7143ffe62ff0667877e52602367720c99ea8ccd3e65a32e70879f5de0216f90f17ae20448220c890f9d89a559601b881c8408e804611a1e5b0bad8256c3eb616bb0ffd822ed760190818fdd821ec18f6095b05ad87d6c3e761ebb0603aec03de0308010b8e87ffc2e620b31257f828042faa09210f48822d442d20a6d2e0c6ec063ffe16f90f178e3ec3fca2b5ae580c7ffc17b23a015e0085be43c5d9301859387c9c12b61f5b0fdd85d6c168e308d3a499564bda0342ff0bdab540415f265e305469eb83aa031fff05468363c938a785914289368c2d8a69c54f008d9dc164e1f2704ad87d6c3f76175b05a38c234e92655472ac9878bc199e3b653040678063ffe45e136819cf842dd61eeb05f9879f43de615f3061582dac11d61feb05c58246c1b361e0b0f0d8296cc5fe0ccf0f8cbd003a40308010b8e8257442d20bdd0bea8841c3c09bc01840082cc495fe0b210610885a4117a3d00fa00c20042e3a1f1d0fff9f7fcc7fe09dd0aee8257419060bd50f5e832f4157a3c7b045a879543d0280010b9882cc43d22092132b4600063ffe17650b7c878bc5df61eaf042c8219413b21fbb063d8256c3eb61f3b06039bfe2c7ff0947119987d1afbff0801060087ffc117a21690f6a85f543d020a41257f85be43c5e0ac3052c827643f76095b0f2d8276c150e16473ff98c23418820ae30fe88e4842f414aff8b9882cc49a027418b17fc7be4db6142ff8fff9936c14bd5cff84ad9ffcad9ff0c010f8e95dfc18320a190b3b825dc2dee09f70afb8583c808a627f0b4687adc2ff215fd0b629dae413b1577fb4059178ce2b67cdb38059cdfc2d1a797eb9bfd936c12bd537fa8059685c3f1d437f843396f4afaff757f04bb827dcaad60b76babfda02c8bc6715b2ab58257af2ff08c52f3f900ccb7a645e328bfd5a7c1b3e417f8fc785fe4c6bd5e7f860087c7418320a1904bb827dc2bee160f313f87adc2ff215fd284782762c4ff64db05bb509fe2e3a1fff0bf197efc10ba0bfd0f0b8345c2c6e09f70bb782c7c13be1e3f0f47981fe2ff20a8d3aa35fefe151a6646afdfc2c2410021fff3adf822043bc20ba704338239c3dce0c17048b85c5cc77f0a8d2a3b85ed4bb7f0a670bfc964bc975d75bf840085c74e37e0c950f4a9a6fab37f0c8d24df5a6fe151a5b78a4dfdbf7c17dd71bf85469e164cd7e56e90f7982e2c17d65d6f05f987a6cede566bfb05f98a7c2e3a0c93225f83474163a1eb306368e08c12a61ef30bcd82a6c17e60d130ff58bdea897f171d0b75827ac3de60bf305f587a6cae0960bf840085c7415464d3f063682c743dd609eb0af982fcc15160d6b052d87a6c1a2617dd0eee83534bebe3e35184c9789a9a7f0c9322f08358c5509653f8fd785fbcf27f168d37ef564fe3e3a1fff056e85b7418460c970b4b822dc3fee0a9f069f832fcefa617e30bc785fe4a53e723f2b598797ae47f7fdf060082a342f1e5e8705629f99cbcce16cf0b7c82e0c1a5e3a3504e382f1c12b61f5b0f2d831ecae85403f90cc82ee2ffbf1e7d05469bd9adfbf5bdf063385e5c3cee67df85469379c2d6d7bdf8f3e98f7ab7bf43df044a8279c15ae635f0b8758f7e151a461ea1efc30043e3a6f5f04ca83654172a15e70b6b8787c3e1e1789286f87e84151a47790f7287be42df2409704a785f3c103e0b8306619737c5c0217c304e38371c12b60b5b0f9d82a1c190e48deae6fc5e24164e172706538256c16b616db044385a1c157648dfbe4296fe42c1950df85469047cbd0e7d1f3df757d7e18da23b4b7afded7c9ebf1ee52baf5dd7e151a5a16abafc2a34fc3d675f854692714bccd7b5fb5af82a34812d6b5fa1af8585c106e168f31afc2a349bcd435fb1cf93e7c873e0c8f042b830042f120a8d22cf97a1c3f425e671f7285be41706090f06618af0cba3e78f905e18f67c40be09c706e38256c16b609bb05dd823ec150e0b2704d387aec2ef61e07064385a9c5c025f9f118a8bb5418827c8504609f404145279a104188d3dc91095f9f8ff282054e8094f9fadcf8323c10ae7d9f10bd9851cc4895b9f8efe9851cc48a514725378775ac73f166721cfc2a34e53d7d9fa822929bc5902094704ad824eccc3d659f85469167eec4e429ebccfc5d5c10ee0a7705d782dbc2dde635b0bf19ba7cc9b6086eb74fc5ed41a1e0a8d25d755a7e8bc60ab6b34fc7ffc14be088d323556a7e3e3a16dd3be952a7e2f6a64dab94fd64bcb93d529f8546964bac53f08a333e950a7e2fc67c9f8bc79847ab93f0c010bc49dc7c18220a110b0882c5cd13e17f90b335a27e2cce5fbb3f339799c12ce1ee50b7c9907c16ce225516775dc7ec23e1e3738619447c131e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa860fe30c2e243ffe0cb10f2485e9c172e0b57066b85f5c146e09370b9bb918788c21f96d230c5ed550c1c461ddd085fe41a5abba10bf182dcc151a546ed430eee8416e664dac430c2a4c195a09d3060b8585c2fae08370b7b879bc3c3e09df0aef820fc187e0ce97bd085fe42d1df7a1ddd085f8c16e60d2d0b479379c161a088d37ef87e7b77439ea10fffafa851b4208bf065f87c5c126e0d370efb82fdc11de0cef0f8f8227c3bbe0bdf0f1f824fc157e0ce935d58363b1b4399a10af787afc147e0cb70f9f877bc1b3e0ab70b078265c19d2417eccd0efa8415e6fea12ec9859dc2bee0c0f0fbb87b142e5a41112d69857f43d6dfea18b7b9202b7d43084d0516aba833d430867067496f4b5d430c010f8e87ffda0421e7304b9835cc16e61f650b72857943bca0be538b59456c86fe635b4b908306414320b970b3b825dc15ee16f704fb857dc17ee080f06078583c4d4a26e906cd85e6c10b61ef305f98302c3e5616eb0ff58212c82221eb7705085b142bfa09d90fdd831ec12b61f5b059382f1cc725e0a18f5b85b142bfa09d90fdd831ec12b61f5b059382f1ce94a5d0f05bb821b410aa440acb90c7ffde04287213405878fb0e430a8d459096a7ca9b645e33c0595a7c1b3e537ec590c7ffc117e0cbf049b834dc3e3e089f0eef82afc938a550113749d9541b360b9b0bcd8216c3de615f305f98302c3c960dcb060d82d2c105609cb0ff58212c3d8a0d8f05c485c743e3a1fff34e297874c5fe7d43059885cc4d2221e7d06679084c14be09117e1082324656a0d510fa8826a414822c170f1787b5417aa095d690085e642bba0805054287c643d5e63ff042c827749d721ee30561973fc3f75fc21840085c743e3a1fff068887a04184217d504908348416a221690f17822f4157a3d0106c298ffc3d5e09dd042c85e0c9d7208a5201f7c0863ffe4033049f7408617120c930fffb07043e9209c506e282f1419ce0d570bab829dc175e1e6f06b782dbc11de0aef0b77a87042fc60ce90546a27041a1e592f0bfca2f0410dac9c0c5e0cf89c3df216f905278273d938217b5223b82b14740255473e7687eec10f60c7b17008904412b60b5b0fad82bec2bf60c070bc4822943e321f150b328219414520c05260272706975e086ec4e0c2915f282086f0687964bc2ff26aaed0e0c33a4c6b5c1c185c48324c3ffef2c1055685ab4102e0bd7047b82bdc183e16df0eef85f7c19d2780b048e85bac13d61ef305f985bcc17d60cab1af782a34fc4df2c18fffbde04148a1ee504f2b0304117e1717049b877dc3e3e1e3f7ca099d7c3dea5e1d05469e164938a285122f09b40cd38a16eb0f7582fcc86121ef30af982dac11d60b8b048d8366c3c161e1b052d9b6c5de01c0c18f8ebdd042dba0c23064b85cdc3fee0a9f069f93d7cefa5f7418549b8d0413a60c170b0b85f5c106e16f70f0f8277c2bbe083f3805be5042fc61f9f0b4785fe4b42e0b0d37ef78d077082d44146a082ff43c2e0d17061b858dc163e) (ReplayFast.packedGroup 4 0xcab0f4d82a34d38a426ef5f0fb7856cc2fde1047382d5c3eae16770fb7827bdb5c209e566a082c3bfbc38de1064b85cdc19d2c4e0f6f0c5e241052169746f0c3005774217e305b9b6b84148a09e57ca0bc78410821de10bd382c5c2cce0be70bfc85a3487bdf1e18400aee842fc60b735b30a3b853dc2170105d38245dd9c21de6cf70ed98589c20cb1051bb91831dc30c010f8eaee8416e60c19050c8586410ce0b970afbac3850081dae1867487ffdf8c2ace10ef082e9c10ce08e7060b8245c2e2e0c9752308779d774217e305b9ad985d9c30a8d2edf6b38777420b73054697a1cd38abba105b99cf84b06649e0e270c30043e3abba167b083064143216190afb8303d61c2826105bb6c38777420d2d2088aee8416e60a8d0b469f87c2df21ef90bdb836dc1706319ee7b0e858596c2eb614bb085fe42f1d9761ddd0834b5774217e305b9ad9842f1e529f27af9c8fbd6c3bba141308797b96c3bba16eb0b4d8504c20c5ee9b0eee841a5a098f0b46aee842fc60b735b3090e7bbac3bba105b9a15851ac217f9613063587774217e305b9ad9841a5a64db044794a7ccb3d8561ddd085f8c16e6b161057c85fe4151a5105069687e84f93db161ddd085f8c16e60d2d3c9f68587774217e305b9878dc116e08570bfc834b4151a793f5dd082dccc1ddb6618f8e87ffc112a1edd0f738335c3cee0baf0b0f82c7c2e3e089f0b4f87a7c19d242e35dd085f8c16e60d2d254f994fb84c356b30447609863c5a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaef068785fe419d2bba10bf182dcd6cc2529f3ccf7d4463ffee911045f85c5c126e1ddf0f1fb6b843dca09e55dd082dccaebde9118649a21853c220bfd0b298785c1a2e0c370b1b827dc2ede0d3f049aad98419d27fbecf08c324d7d42ec1106118314c112e0a97059b87cdc101e1eef059f8337d77420b7349088f08c15361ef305c58a645eb02b6613baf82e3b2423bba10bf182dcd6cc20a4504f287914171ea01104d77b04617120c935f50aee842fc60b735b30baf84155a16ad040b8285c17ae1fd7057b825bc3dbe1fdf06afa0044148a09e50f2282a3c195ea0118bfc94a7ce3d58011dff085fe4151dbfe18547833a42e3abba10bf182dcd6cc2091d294f85bac13d67bdf0f7982fcc2de6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e2d0fffaa2443bd21fa706338365c2f2e0877063b823dc3dee1df70ffb85add6cc217f9067499f7b512308010b8e87ffd7742b661758883254152a16950f4a85b9c13ce08d7056b825dc1b5e17af060f8287c123e0d1f0f8f8327c153e0b0105ce824d42e1e17f90546833a4904deb1185c487ffdea221f4904e28339c1aae0a770f37835bc11de) (ReplayFast.packedGroup 0 0x17742))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 65, 73, 87, 97, 153, 181, 193, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h40, h65, h73, h87, h97, h153, h181, h193, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b36 b43 b48 b76 b90 b96 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
