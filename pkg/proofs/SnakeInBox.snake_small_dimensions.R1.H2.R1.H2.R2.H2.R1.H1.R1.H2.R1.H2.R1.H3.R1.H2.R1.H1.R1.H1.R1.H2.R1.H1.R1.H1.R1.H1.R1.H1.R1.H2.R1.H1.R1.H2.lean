import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(35,true,true),(19,true,false),(11,true,true),(11,false,false),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(19,true,false),(11,true,true),(11,false,false),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 10939883651) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 90719709601923)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 118482109704489460334379140) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188128672001376388))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 44531361898505) (leaf 44531361882121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 83418980840616371454885892))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 1015176725534081272640691126410) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 1368103))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 93091568025198314593337380) (leaf 99517816152213))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917177864399489368212))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184553) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001260044443)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 57729259987013) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104501263))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 132505178595533))) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 46734814781461)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 134704470204565)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 52232641470487)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 52232641372183) (leaf 65427317907479))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693)))) (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504007331)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 55531981545509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 61029942616163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 131407277777123)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500738633) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4424073))) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4456897))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4424141) (leaf 4440525))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522457)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 13690830867) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 11275165736)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677687854) (leaf 11677818926))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12214558774) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 14227767355) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 16107044923)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 13691084876)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14227955796))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 4496334851))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 21441080778755) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (leaf 110512261177481) (.fork (leaf 118480929112868742923075716) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 119690002524450360552145028) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 44531361898509) (.fork (leaf 44533509398543) (leaf 44533509398541)))) (.fork (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 114908697059465))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 46731190509573))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836371463) (leaf 100615985488007))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51131384569883) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 105014032031895) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 29140078338053) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 97318121824421)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 97318121824393)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 97318121808009) (leaf 128104984289417))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997156145060937864) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 24741897609229) (leaf 33538124898317))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 130303739125925) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61026049810447) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 132504104607889)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 1482805) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322675) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135802505322663) (.fork (leaf 132386453901671256282251414) (leaf 136902151184567))) (.fork (leaf 136902151184565) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 139101174472861)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 140200686117023)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124808194449539) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992707948676) (leaf 98531217785703672605851654))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705))) (.fork (leaf 119310502109321) (.fork (leaf 138430640403998419151503498) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 100949364644900102929465358)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 53331750412305) (.fork (leaf 114912858317001) (leaf 64327672045651)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 134705007239381))) (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 134704738771093)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 65427317907539)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 142662397308512430458568856) (leaf 142662397308512430458470552))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 121510330736797) (leaf 143871470702081848601378972))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 144476007398866557538582686) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6913024067) (leaf 15504023779))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029808365639) (leaf 65427854876711))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 127008828350631) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)) (.fork (leaf 132506789404873) (.fork (leaf 128108608430249) (leaf 132506789388489)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136904835670185))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826438291503))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 68727597867061) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 66528440279095)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 8389615707) (leaf 8255332459))) (.fork (leaf 8255266907) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4227333) (leaf 4276485))) (.fork (leaf 4292893) (.fork (leaf 4292895) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4292909) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4276565)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227429)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4260217) (leaf 4227453))) (.fork (leaf 4260223) (.fork (leaf 4505987) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4440475) (leaf 4424093))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4555177) (.fork (leaf 4506027) (leaf 4555181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522421)) (.fork (leaf 4522423) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4456905) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489677) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4473317)) (.fork (leaf 4506085) (.fork (leaf 4506087) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4456951) (leaf 4522491))) (.fork (leaf 4489725) (.fork (leaf 4456959) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 1532043) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 11275493416) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1532051) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794195)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 1990803) (leaf 11544059948))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 109962437656616)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 100067101294636)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 100067235512366))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 14698332214)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236))) (.fork (leaf 14228611156) (.fork (leaf 1925307) (leaf 16107659376)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 116561923440716) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 1925339) (.fork (leaf 1990875) (leaf 16108052592))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x54a014a87250325604940895004a0f8ae0f1407150d8a058ac06283a2a0d15c0a28122a01141e158385018543428142b8085070541828082b040a000a87f9783f901f9437c817cb01f20ef28379017970cf204f2807907b960ee406e50d72e0ae402e50e720672c09c811ca00e587d903d940ec836cb05b201b287597c1ac80aca196409658059079941cc80ccb86990299404c838cb063202328219700320fd283e901e961ba40ba501d2c3b481b4a05a419a58269006943d4bc1d480d4a1aa40aa580a9072941948094b8229002943e481e4b03920d9282c9701920e92834901496092401250f12c1c480c4a1a240a25808907094184bf02120412800907f160fc407c50de205e2e03c41dc506e202e2c3388138a01c5c3d881d8a06c41ac582b100b143988198b81310231401883e8b07a203a286d1782d100d143a881a8b02a204a28051079170722032286910291602441c450622e0444084500220fc2c1f080f0a1b8582e100e143b081b0b02c20cc282617c03083d0a0e84068586a102a140508390b8321012141108010b0f82078281c170d82058280c1074160d0405050482c02083c0a0e040605868102814040bc3808180a04040805800107fe41ff00ff386fe02fe407f03bf306fc02fc867e704fc00fc87be03be606f81af9057cc05f039f20cf804f9823e003e43ef3f83de01de436f016f301bc0ebc835e015e70cbc04bc805e079e60e7806790d3ce0a7802790e3c063cc08f010f200781fb9c1f700f721bb80bb980ee076e41b73c0b70337209b801b987ae03ae40d70357382ae00ae439701973025c045c802e70f9c079c81ce06ce60b3803390e9cc1a700a7209380139878e038e40c73e1a380a39011c0e1cc1870087208380039c3fb01fb207d81bd982f600f643bb383760176433b013b300ec0f6c83b6606d81ad9056c016cc39b019b204d9e08d800d90fac07acc0eb036b20b580359c3ab01ab2055809598056079641cb381960696414b004b30e2c062c81166085800590fcc07ccc0f3037320b99f80e6076641b300b330ccc04cc806607a67074c034c86a602a6602981c99064ce04980899004c0f8cc1e300e321b1982c600c643a301a33028c048c804678786038640c303433050c010c870603067020c040c800607fa60fe807e90df4e0be803e90ef406f4c0bd033d209e9807a07ba41dd00dd30d74057480ba7c39d019d204e808e9803a07da41ed00ed386da02da406d03ad306b402b4865a704b400b4879a039a606681a690534c04d038d20c680469821a001a43f53c1f500f521ba80ba980ea076a41b500b53866a026a403503d530754035486aa705540154872a032a604a808a90054c3e501e5207281b2982ca00ca43a53fc1a500a5209280129878a038a40c503453828a008a43850185302140414800a70fe407e481f206f260bc803c90ee406e4e05c819c904e400e4c3d901d9206c9e1ac80ac901640e64c1990099208c800c9c3e901e9207481b4982d200d243a93835201524129002930f240724819261a480a4901240e24c189008920849f00240fc483e201e261b880b8901c40ec4e0d8805890cc404c4c03103d120e89c0d1035120a88028987220322409130444004487c203c2607081b090584f01840e84834201426090801090f040704e06081a0905040104c381018120409c101000121ff00ff181fc06fc417e301f80ef8837c017c619f009f100f8fc3de01de206f01af182bc00bc439e019e3813c023c401e03ee307b803b886dc705b801b8875c035c60570197104b8c02e03ce20e700671869c029c404e3c38e018e204700871801c07ec41f600f6386ec02ec407603b6306d802d8866c704d800d887ac03ac606b01ab10558c056039620cb004b1822c002c43e63e0f3007310d980598c06603a620d300531c126002621e300e31818c068c41463808c070c4186008630418001887f460fd007d10de805e8c07a03ba20dd1e05d019d104e800e8c3da01da206d01ad1c15a005a21cd00cd181340234401a387d403d440ea036a305a801a8875460d50055104a800a8c3ca01ca20651fc34a014a202501c5183140114410a000a387e403e440f20372305c801c88764706c802c886640264601901e9107480348e1a900a9101480e48c192009220891e00901f1107880388c3620162203101d11c1a200a22091001118784038440c2386840284404203823060802088204600101fe107f003f0c37c017c203e1f0ef006f081780678609e001e10f700770e06e01ae105700170c39c019c204e1c11c001c21f600f6181d806d8416c301b00eb0835801586096001610f30f0730033086980298602601c6106300230e086000610fd007d0c0f4037420ba1c07403b420da005a186680268403430f50075081a806a860aa002a10e50fc1940094208a000a187c803c840e40364382c800c843a401a4302900490804870f1007108188068860a2002210e10c184008420820002187f003f040f83c3780178203c01dc183700170433801383807007b041d800d830d60056080b070e60066081300230600c01f4107a0c0e8036820b4003418750035040a83e094001410f200720c0c8034820a400241c3880188204400841801007e041f0381e006e04170007030ec006c0816061980098100c00f40c1d000d021a81e0a8002810e400640c0900110200801f01c1e000e021b000b0180c0074041a0381400240402003c0307000300868060a0002010e000600c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b06c5837cc1fe60ccb077582324136a09c9055a448561c4a0e85092487922302b040105448334c08661df905ed838ec1f020df306858262c13961025059844b9608020a8904b8829c421cb0f8104f8823222ecb0d3706f7845641b560bab07d5837cc14160e0b04f982d2c1f1614658244871241e111065849882b2411e117a586fc83de2374b08f1024444e9614661da587ee86ee415cd19a587128388c144a0d2307b28119c13760a468a52c2b14146518a585908248412711f2585f98102c1fe60a0b06f5823ac126a0a748892c39641a711e2584918348a2c4b0ee705dd83dea244b0d230e12c230c14651425824c83f72304b0de90520440961aa208c88fe2c37cc199517c5878884f62378b043b0f6444f16158a0ed88ee2c280412420b21045c4471621c21f008f62c3f241a1116c585d287ec43d9112c5877682a72398b0d4d076a45316153a0d090862c49641e351f4584f682a722e8b0f3105988244431711d4586f982f6c3d91194587c5856641c161645824d82a72348b0e2904e2810ca388b0eb905e7451160802099d04c58362c1be60ff3054d83bac1dba0ee5075a4461631c20e9c8f42c3adc1f6e092d04b085aa413160f8b06f98382c17b6049b0f6483a723a0b0f63073c454161d760ae68c82c3ae415720dae8f02c51642d511605824d83a72340b0911050a829841e620ac106c583fcc161517f9856183af414b113f9865d83bea3bf309f30205837cc14160dab021d85ee235f3132907d344be61f020df304f9453e611a60f5304f18264c1465177986ce8234c1ea61b6105f18239c1fba0f3b057e82bec2321127984ce82fac15360a0d076e829542b8117b98f648299237730ebb071344ee61ac20a408edcc39041f0115b987128230c158a0dd88f5cc3c242fe20b308d5cc2a7417da0e9d091882a723173040105448234416a20f8104f98102c1be60a0b04c583b2c1e620b110464448e61b260fdc8e1cc369c1f4e0f3b075d8239c16ce1b608decc104c136513d98b5482d641b160ff3059544766133a0cd3024182a0c1306046f0788834c413160d8b06f983fcc1e560b2b071c8249411b1115985448334c1b0a0b8505324496614160b4a8e2cc39441791145987c58382c0935105985a38231c1e7609bb047383d9c36c1159984c582e2c1be60a0b066582d2c21e1129985448334c1dda1b51098c837cc19960bdb0f3844c6615120cd304a58386c15b60f09024482d341d92199107294506615120cd307d6811b425d208c908d48332c1f660df304a582b6c0912048d072944ba615120cd3021483fb41e12043309708252a36d3040105448346c1e36049b06f98282c1c1609f3066582d2c1f160f090244810a4119204710564862223b5308e707d38410233530dbd07ee446a6151218a9066945aa61e220eb9079844aa616220f308e54c40a41f4d14a986a2812ca31530fad0236859423e530bd1052045ca61be6094a8d94c3fc41f011329875d83d1a3a530b31079882d441a220e1108c0458a617b60e3b06f98342c131609cb08e8440a61d7609fa8fe4c3ae4166117c9855186304094513c9875c847423b930e2505d482e44156111c9850c829023d930cd305b983dcc086512c985008367417d20de90864c3f7413320a408ba4c262c1f160df3070582f6c09361d71074e47926140208e105b08290224930b2d0ae84712608020f31059883d0408420f808bc4c262c129611b089c4c26741ffe0d6b022d827541daa093d07fe46a26133a0cd3072e825740865188987c08108412611f0982008267419ca0d97045b82d7c13be0ea90f04c69c42c131809054e83c6c14160d6b076a4602637e20ed48804c2cec1e76047a8bf8c5d8416951bf18735835ac16d60df305058382c19960b8b078d83d2c1d3a10f104d28474221e30a89024483c241d9204290464475c615120cd305f6837b43ce308c904b6810ca34e30cd305b983dcc174a0fa5021987ec617b60e3b06f98342c1316094b04e5846c609121b31078445ac616760abb06dd83cec1d760bbb06d382b9c1a4e13408d98c2a2416620f3107e482b241191113187018100c1fb916318468834441191123186f68554238630e6b06b5837cc14160ccb05c583c6c27a30e9d0ee8c4744153915d186dd84a0435a111d1854482cc43ea20f308d68c2cec15760f3b075d8259c15ce1b608fa8c28a4139208c88da8c27b41dda15508ea8c11e4145d155185448334c1cda0a6d0b28c2324086609cb0685838ea28a3099106644614614020d9d08c882a8413321f61021a476461a66159187d9810ca33230d3306b6446461c4a0479022c45a46146a0e35025182a8c1efa0abd07ee4424615da1b110aa082a7236230aed053a44c4615120cd30735835ac1be60a0b066582f6c1e3613e1074e82a742023046d07d685f8611920fed021944f86151204a905548232233c30ded021944786175a0e9d055a85304163512e186f982f6a39c30b6b07058276a31c30a0b078d443861e7608e68fb0c3c541fb91761850582e2a36c30d9d05698234c1ea609e305f1877041465166185698278c1d660a4c8e30c367411a60f5305f1870823f431521056945e8615a60427071383cec1d760da704b382b9c1a4608d307a98278c224114a185698369c1f4e0f3b075d8109c11ce0b670a10454861ea61e210890c29cc14651e2186ce8234c1ea60ee30e10c2df41fb91421846987f0415660a328fe0c367411a60f53065e877061d260fdc8ae0c334c14360bdb07a685b061dda04328d60c3fcc08360a8c8e60c37cc1a3514c187f983baa31830d9d05698350c1e8615808da0c27b41191134185518450409451541868d837cc13d5114187e18367415a60fdd04a18288c14651441851183d0c1465104186ce82b4c154604a305a18230c2b030fdd05e1828ca230304010544828bc165e1c808940c2eec1a4d1c8187c08232408161081850583b2a3e030e250569833cc15e60a328e80c28041b3a0a59022c837a417d20f19024c870061fba0a41069382eec1b75) (ReplayFast.packedGroup 6 0x9a5075c82ae437061c030c91837cc1a960b4b054583fcc1416048b053583c6c1d3a0a9d0e618666c1c0208c10498827b419a1199b820083e04162a0a21023684a6e1d2209308e4dc10042a1a111a8c4dc100419960ecb06f98282c13161c0302058269422370b31085183cc22c37040104ce8334c1ffe0fa90234829a41cd20969048b810dc1c1e0b0f05c78293c1c9e0b4f04678333c1a020f01052e835743466120b04d283494094a0b05048283414351615ab06658272c1be60d0b02358346c1c760b150dd5c3a741f5a12c50219456ae15120cd307ff84b2c1c121dcb068d82c6c09360df307f98382c14360cdb024582cac14d6095b07c5866f416620f31073882c341d2208c907ac828a41c860ed30549823323b970e9d054e83c3423a20b1506c583fcc14d512cb86848632c1a9a0a9c8c65c2a2419a60fff068d82c6c09360df307f98382c15160f2b06ad829ac083608db07c582c5416620fc90464811b4172a094d066883a34147208e307698270a35170a8907f2867341a360b1b024d837cc1fe60e0b06658292c1f160b31079882c44119208f10f624482e1c4a1c95024483c2425e609f70c6983ee421e619cd0b698346c1bee0df3055c8332c366112f38b5483ae438061fc50d98443ce14020e2506ac83ee431a6195d0ce68273c1a360ef30201837cc19960eab0d9882bdc164a0ab90742837dc084604990f1983bf41e4e04a7055383cec19760ebb057d8369c11760ffb067383c1c3a020b990691837a4272a0a408f19c384c1b2612628d19c2a2412960d4b05a5837cc1fe60a0b0665829ac1e360e9d054e86734162a046d0da045b4e09120f090f898714c166a18d38e01837cc199617538ea983fcc163610fc8ea9c2a2409160a6b058a839c411920e9107e4824c238a70e250247865741fca09cf074783bcc15ee0d030f12836741b4e0ba7079d832ec084e0b2707ee82fa417c60bbc8f89c38941b3a0cd3056983e0c16860cc3046183f74091e04270713865741e760ebb04e78259c15ce0ef30519836cc339a0d1b058d837cc1fe60ccb075582f6c12761b31021982bdc164a0aa505368340c1d0a04b3023182d4c1c2609930931c3be41fed1c63877a84e8c30c709f30205837cc14160ecb0bc444e8e08021f2305a583d2c14160e0b05c582dac16620f3104ea8375421470a210fa147c8e09120f090e2482e2c14160d6b08914648e2c46112384ea8470c1ba916238735835ac1be60a0b066583c6c21f91023871282e1c1e0a0a048de1c22e41fa20a408ee1c3e0408e219c386f88232223870401024483c24198212c3871083e0239870401023a8115412621f43846083e022e870401054483454082a0f810710828841e12093106a582d2c1fe60a0b024583c6c1d2209c9074e46e0e13e6040b0ec1c37cc14160ecb0a7e4460e1ad61bf1050583c6c15391283820082a2416960f4b05058382c1e360b6b054e87af413aa0dd504aa83e04118209310901c28a419a11c0384a5811ac1cd60d1b0244837541d3a0f0d0cde477f6218a0a9c8afec36741e460b230f808240c3b491afd849183c8a25fb0f91066182f6229fb094b068d843f6297a0e9c8fbec3cec17f60d07072c83ce23afb0e890712836a417520cc88f3ec25641bb1167d82388232234fb0401067a86e3238fb09c1056c451f61c8a0e6d0248837223f7b0f3b073d45ef61a3611dd09dec37cc15351dbd824484b941e1119bd82008330416291ebd847a83e5413a91abd871283d1419e208f88a5ec43c4153918bd84a98354c12260e63021946cf63e021340899ec367415a60d8305c182c8a227b0a0107b084ee22c7b0b3b055d836ec1e760ebb05dd8369c15ce0d27082046f7614720cd089eec3a74153a15dd8736829b421b911dd8200826741a360f1b06f98282c13e60d6b08264437615120cd3066582f6c2fc1135d874384ed4142608f88caec10041512099d066983ffc29da17ad05c082f5c1e020d5d0ce686cb41a360b1b078d8126c1be60ff305058382c15160ccb05f58286c1ab60bdb049d82d2c1f16166d0582812241e121b3106f882a94157208c9073682c441ce20931050683344172a0ed504ea83d341a260a5302198370c09660f350848453b60802099d024082a041d021b2d0956866341dba1e8d06fe83f941ba9166d854482bb413da08c9058883cc412620ab9066845eb60802099d0e1683604365a198d095683b741bfa0a5504ea44ab619a60a9b04cd837cc14160d1b021d858b2365b0cd30735835ac2a5b0df3050582f6c1e36162d874e82a7414da16c08e16c65d43d9a182d82008267419ca0ae5076a835ac14160f1b0ce6c3a7436a20a9c8f66c2674249a09a50e0683b741bfa1b4d04ea83754142a134c8da6c6cd419a5134d82008267412aa097d07c08254c13e60df3056d449360802099d0a86870c4209b198d076e837f4371b09d506ea82554142a0f808cc6c105417fa0dd48f46c26741dba0dfd052a82c4c13aa0e6b06b5837cc14161279078d829b41d39150d84f98102c1be60a0b04c58346c1d9613d08e06c10543169140d84ce857d4082a0edd06fe82954162612f504ea457d6133a18b5076e837f416260dd5097ac738412a51cf5820082674175a0fe508f083a741dca0d35068d837cc1ed5197585448334c1536099b06f98282c1a360ecb021d841d61d3a0a9d0736829b42fc113b586ce82bec1d0e0b9906bc8126416320fdd053c8249c13760a868c5ac334c11e60bfd06ea86cd61cd60d6b05b5837cc14160e0b05ed83c6c13b60e9d054e8254c14da1590881ac629414011fd5869a82ad22fab08f307d282e7c1bfe08ff0b6246756157611d58a8287c023dab0f25075283e943d921df905ed838ec1be60d0b04a586d5613961a5489aac346c1e360df30505827cc19960b4b0d2ac1004151204890784839c41ae210e48fcac1094117117958bf881222372b118505a544e5614020e25056982c8412421dc5059c82894384a0e588e4ac3e2c328a0e0b0b024425615360df305cd45c561512)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13bd068d4b786133a32e106f98252c15b614c7076e8266c1b360a0b068583b2c12161a549970c267413e60ccb054d869541dba08cb0a638342c1bb520e1821782cbc145e0ef513b0c70c465813b6184658695256c30cd305ed834ec08e6043296b0c2a2419a6044507ac82eba52c30fc306c983bf242c30fc505194f98627f209869730c29441791366185698294411da306105194c9862e520eaa9130c367415a60a2307e184e9248c304a106ba4e18615361d8304cd4c186334a3ba1065d83fec1c0e1e7c93d0c2f1419913ba1871282b4c088e0ba707b2839cc1a4535a1853382eec12f539a186b683a725343098b07c5837cc1c160ccb024d85d2415393aa1850083a241c4a0ad305a2827a446420cbb07fd8381c17b20ed907f08291412b20423024c8348c39520b989190c36741df60ba705cc823f41a45392185008a8841e76047b057d8281c17320a59097e8731a54430a0106ce82cec084e0a4107ee82a5414260bbd0593832ec1df60b990590829624f830b6d0dec4ef0615f60efb079d832ec17f60e0704ac83b624b830961077a8a706230632c098e0c2a241e620931055c8480a6d83040102448a6041e8209309960c10041512099d0b8386a3c1daa0a7d1680838044d02254105c583e2c14160e0b05a58126c153a0d4d04f6859f41a112541820082a24648209a5059883cc41e820a11046483f24145214c49920c53f41be60a8b1420824c4530233810dca4a10608020a8907a082844091208c905a58282c1e361f4499c0ca60416960a0b078d875bc153a0ab91b404a606151204890784811c41f9208c89b40c5a7c15112681820082a2419960acb06f983fcc1316094b068d83a2c153a330104d282ae409120f0907a0810a4353e09309980c10041e620f410e6d4b406275e153f0200826741ffe1d7f074e8346c16360f1b024d837cc1fe60a0b0705827cc1516048b05a58116c1f1615ff04d282c1416620ffd0510829741f0115ff820082a24259e0489078483c0436620eb9055c86dfc12620fc905ca8334236ff0a89056483a423aff0401054482674223e1adf0e4a86e0c29fa0fd9098f837cc149e08cf07808297415160bdb0e4f862fc126209c907488122c1fe60d4b058d852f2317f0a890caf826241d920cd10244875c43bf9153f8200826741ffe0ccb07658697c1be60a0b055c8262c12960d1b05cd8102c16620a9d051084a7c1f020b05052e83ff235bf0a8904ce8447c392a1b83098f829741bee0ab9059883cc41392195f854485f5c11920a29054e4697e08020a89066582b2c1be60ff304c58252c1a360e8b054e84a7c134a0b31051085a7e14521a9f823a83342253f0d4d07844727e15120eb909e482cc41e620a9d04e485f5a263f040107c0859bc14421fc8888fc10041512099d07ff82694160a0d050a86875bc14160e4b05a58116c1ffa0f9d022e829741f020e2105108342416620ec904c583e2c11e20df307058421c2c891d6f85c583c6c3ba1196f8744833241ba21fc68b37c1004151212cf07c08352c14420ff304988122c13920e9089d7c26741ffe152f04c582e2c1f161c9506f98282c1c160b05022d8126c1ffa0e9d054e83e7408ba15dc8a97c2a24379e094b05a5837cc14160ccb078d83a74153a0e6d0da047f3e19c21009052046f3e0802099d0c6782974259e09a50a8682cc414420f808967c1004370612c307844633e08021a4f0dc183c241c420f8105278233c339a0f1b05058116c25ed1a4f820083ffc134a0b050a8682cc41e620ffd051082c4417360f810beb837cc149e08cf09ee46a3e0802099d049e823542e8e1ab707f2828542eee0d1b058d83c6c1be60ff30505827cc19960a4b05a58116c25ee0f810afb8269416620f31058885f5a2bef04010544812241e121dbd02108419225ef099d07ff8293c119e0d5d0cae83ff22eef0401054483a74153a04b5073683cc4126209a5055c828a4370608c9066582b2c1be60ff304a583a2c1e12042107c083344149e08cf0d5c46ade294e1357075c8543416620f31068885f5c1d3a0a9d08e8858a419960ecb06f98282c08d61f67058a82c141f5a1389096286a222faf04010544826741ffe0d1b078d837cc14160ccb05a58116c11920d5107e483e041e120d5d058283ff226af0401054482674242e09a505828543416620f310b8b85a5c16360f1b07f98282c0916138907488357415920f810210834222d2f0a89074e82a74139211d107488332c1be60f0a8b8bc352c16960ff305058122c14d60f1b074882c5408da0e9c890bc100437061f6706f98332c32ce0f8105278233c31ce0d4b05a583fcc14160a6b078d82c5439cf0e9d084382a7231cf04890ba983c223ecf094b02358346c09120b150ab3c3c341d391967820082a2420ce04890784827c4084208c90564824c220cf0a8906a582d2c1fe60a0b0245829ac1e360b15074e811b411920e9106a8824c2294f0401054483804198208c10798824c4134a0ab902448252c16960df3050582a2c1e360a9d051483ed419a11fc78744838941b3a0b3b06bd8341c084e0cc9096483f74084a0423045c4731e16420ce08a63c267419a609a306d18394a2e8f0a8904ce8262c1b160b8b07c5872541be60ff305058382c160a0ccb053582d2c09361389074e82a741cba095d06ae811f4210e15dd0cde83424085208c904b6849e2210f046d07d6843722e0f04010544827541baa0d9505f28586c3af6113b070a834543ef6098b06c582e2c1f161c9506f983fcc14160e0b0682827cc14960b4b024d83e041d3a0e21068483b2411e11f7b8e4d826941d721b830ba1475ee08020fe5050a84eec393609a50dc18648c1f020b4b05108282c12620f1b0dddc12d41d3913bb82008262c1b160b8b07c5872541be60ff305058382c1a0a09f3052582d2c09360f81074e838841cda08f10684444ee0802189b0a6d8262c17160f8b0e4a837cc14160e0b04d2827cc1696049b054e86b6c1f021dcb07108342235b7040106608736e1a9a0d088a6dc10043936) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x427082c85de41ace0f67065d826ec178e09a706fd8296430a20ebd052082b0c1b8204950b304c6e6140217a1082c870e42ef20d2306b383d9c74720cbb04dd83c5417c60b2706fd82ef430a211c8905cc259c667209e304694dce614020ec10e3e4ece61d0633f1071f4cce61b3a0afb075385fe25a730e6f069f83ae47c22276105c582e9414161c631b1cc116c1ff926398d388a70274730d9d0e3083f741ece08fd04dd837ec08b12439849685b144ec12839824d8f5c260730abb08ea85ac27fb30abb08ea858f26fb309450521812ca77b309c105204af6661620d6c99eccc74415a523d99be8844f443b20f3b073d8369c486216250be4487661af608e712188d6842f9126d984ce8334c173a0913021989c4417b6043b071d837cc14160d0b04a58102c36a92f59871283d0c4891275996f082ff444212b5986ed8f5641a1608ca9eaccf64465212d5998948ff2444b21b3d047387ef444512159871283bcc1a060b529b2cc267417fa0dfd076e4a966198e25290563489661b3a0a031ce44b16614020e8907128367415a60da705d38119c1e760cbb04dd82cec1f760d7b05fd83b1c084e08e707038291c14820cc904ac87c0445320fc3051183f7414660be909e248a6614020e2505698bc6416ca0e650562828cc4092041d12304bc661d120e2506ce83b6417d212c907ee835541aea0b290494834a41eca0d9907504846614020e8907128248c50320da7079d82cec1af60d0705208332417a20f190fca4a06616460a030afe4806673d228291ee483c8c15460f3b07138248c12060a07075d88984080e22b09cf4c28041c4a0d9d05698369c174e0f3b065d82cec1af60bfb06838351c1d8e04270473823ec1c0e094705638379c5e5226a91dd48248c44d20bd906f482fa425920a4107ee865bc11720a0304b2828946cc20a3305da826cc5cc20f8d04ca489a61d120e25056983994198a0ac5045c8332414660f19024c8107416aa0d749dd4c28041b3a0ad304ac885242b7209d90519837a417d20a23020e829041fba0d5506ba49aa614022ca904ac8852413b20bd10c124b2a614020e89071283f4408620a410664837a470912f298500838941aca0b6506ec82f6412b20de909648248c37852529879d832ec174e28289894c109c1c4e0d27079d83aec17760e7b05bd836ec47912229857383b9c1d760bbb055d83dec4791282982138239c3e023dc89fe4c369c14ce0f3b05dd82cec1af6097b11e4c44f452613dc986ce83c8c15460d7d1ce4c240c1fb929c982138389c1a4e0f3b075d82eec1cf60b7b06dd844f4486122c986f182de279930e890569835ec11ce30c913c48332261930ad3047382f9c14660993108849d2615122d4906694ad2615120ccb07e5838a411912d498776827b42ca1254986bd8ee241e76040316e8485261d120e2506d382e9c1e760cbb06bd82fec1c0e0cc904ac833141bb12449846289f0270930cc505ec4a1260896094b0dd24812615a60cfb047383ca44f13041d05194ee261af60b7b079d83aec1b4e0e2706ce8e7441c060fdc94c4c3cec4c21318985448334c1c3a046d07d68691411913a89970882eb41fca1ac1058d4f22613160d1b0ddd83cc249130e4307ac4e22613861bdc9444c334c126608e29044c4b3c1da93f0984a5839ac1a360f091c8483b5256130e55076a4cc26080209f3050d83e041fe20e5506664e4261a9a0f1c9484c5e541e6131099cf8810024213040104c58252c6c130b31021083c2274130ff305f94a82613e6040b06f98282c1a36043b074e8c5c41539280985ed83c6c7fe12009821d8ffc61d3a0a9d05448334c1dda09ed0f384cfc659e20f6e91f8c100413160e6b0798823041da939f184c58252c1e620f4102444fbc6151209f30205837cc1416098b076583cc42c620b309678c5d1423b218b90468828542e2930f184ce8346c1e360df30505827cc1ad62b718d3e8cdc61baa0415076e4f5c615120cd30f64841d24ae3099b0cba8a5c614161bc498b8c2a2420220cd29f38c7b241d3a1ec90eb882a7274e30edd068a83e0264e30a89066982ab41d5a0f1c9a38c262c3a8a29a09c38c100413160e6b05988288413a92fb18200838941ab20b3105a88254408420d6f057c8248c1dde04a306e287df41b4d21b186dd84a046fa12eb185a883e026d63094b07358448a7563279104ce4aac61a363cb1078d48ac612b215b89e58c37cc141609f305a58c2c271630a3d07ac4a2c6175a35d09858c100409120f0906b886ca26e63040904fc49cc61b4e0fa7079d83aec084e09fb10984b4c617360a5b06f98382c5421293185008a8c41d1121318f248f7427c6304010544812241e120ff10ee14a8c63afa0ab1025883b4413a214510520490c614020e890ebe87724156204b11488833226fa30b3b055d83cec1d760da7057385f227ba3259108c84b7461b4e39d09ae8c3dd415da0f1c9ce8c128c5b220aa298e8c128c28820aa29f68c934415a52ed18a508350c1e86226102514ab461e620e1106888605279a3040907844b34615a623511268c109c1c4e0f3b075d8369c12ce0ae71ba8c128c154608d307a982acc2241235186ce8d1441e7608e71b2882d9c1ece0ebb04dd83e9c118e16909b28c234c1ea61fa1112886be40945225186ce838d45f220a349a28c3674168e0967071a828d411a60f5317c8c26f419fa0fdc93c8c11f41cfa0ef895c8c10041b42046107c04f6461be20f0896c8c3d0c1a86226092c8c296414020d9d07f48106421913e91823e83b725d230b510edc4da4608020a8907708378411b13291820082a2415b60ddb06f98342c13e60ccb04658232409120f09023886ca24e230cd3021982f6c1be60f5b056d82b8c1aa535118711834e24a230f4304d94e446138a2b609488c364415a20a409088c288c12e53e11857a85aa25c230bad067a83a724c230bfb06838449254230ccb07a5869524423096306a98b04615b60ddb06f98342c13e60ccb1db0480461512099d066982ab41d5a0abf07df812741dba) (ReplayFast.packedGroup 6 0x2f6d131c4dbb61c4a0b4504f48e89414b2318d0578823e41d0e0d87079d83aec17f6090704ac8dce25edb099d07ce8c2d24edb378d07d28a70256db096705b388db61e760ebb047383e9c67b1256d873083e841f01296d84b083bd408020a8910ea83414120a2c6d07f383cdc156e0bb714e04b1b65f5a3ce518368239417de29c09836c9eb4132e0f9714e04beb615120d491b8249eb608020a8906698ccb441c20d03179689704088a0a0f05d78287c1dde17c5110685aa41fc60ce9070c82c641532098b1d12835bc1be60a5904f983cac631a2e91021c4bcb60802099d067282b941bde16089996cd9346a5a0def05af860b26a5b314d172681004133a257112268fde4179e0af710e682674339a1b2d18788346c16360f1b06f983fcc14160f6b05f583bac1a6a0a0d16e682a44142a214d076a8f73614fa0edc96e6c1004133a0f8119848395408fa138890e6c6ae41a360b1b078d8c3c41be60ff3050582f6c165608db049d8bd34173a0443069e84e244a9a0cd897a6c26741dba0ce3023e83ef47a9a0a6d1bec4f53619a6043306f68ad824a9b0455054883e02529b1a7d076e4c5367ef2042e90a6c1054088609b49726cfde41e5d364d9fbc824ba4c9b040104db8363c14be3271068d839841f4212f89226c27cc08160df305058346c1d96043b1eb84de36155e0f2f0597828bc1c6e243891c6c26dc1b1e0abf07df839fc64e217bd051f4c6363f9e0a0090c6c5f5453813e8d98868da325d1b198d076e4da361a5a0b050bb283ae415720baf06b78e6d4608a0d9d056982bec13f60f3b075d8341c084e0f2707d383f74208204231d228348c11860975051982e4c1df9310d847383cec15f60b99071682c142eca0eb904f482eba441b04531a0689f547f49340d85448267419a627d507f18373464aa36f5021e83ab4135a0d8f052f82afc1f7e3271068d83c6c1be60a0b050d82a6c1ad63e25076e4dbd608020a89193a826041b0209b106d883edc1aee090106848252c1a960f4b06f983fcc1c160a9b053582dac4faa0fe3192a8e6d4676a099d07f18c954087a39b512ea83b74166a0b15076a829f41ba932758200826744faa0fe3192a810f4736a33b51dda8339415ca0d9705af8277c3c113bb5969a8dc14616933b585968485424922cd107fa8b1e4637139b5871282b4c17d20b4305cc827ec1d760fa706918248c144614a51de04f2d616e60f73079283a94174a268515684c2d60802099d07ff8a704174a0fa50d388618c11ba0e5d1d1a8718a5a6b040104ce83ffc15ba0ad704ae8a704174a0fa50e318618c746b0ffd05cd83e6c08b60a5b06f983fcc14160e0b06658292c17160f4b17eacdb042bee0f8093eac239c15ce0f3b075d82bec12ce0e271d6282e624bab2165020082a2455aa21d584d8836c4126e0eb7068485fc42d512ad584ce83ffc49aa0add056b825745a7124d59b828a7041f4a1a71071f8267419a6243902418260c08de16a907888362c17160ff3050582cac1ad608d907528cb027cab098b07c5837cc1c160ccb05ed8a0e264ab0d9d102a8116415f60dfb079d826ec084e0f67116248156242a2795079d8fe944a292795850083a241c4a0d9d056982cec1af60b87021383c9c227a0fdd06c9885641ace0f67065d826ec14f608fb06f3837ec173209c1052083c841a420efd08118101417860e6506b282f1412f20a3314428332413d20f6d0e2c4945614020d9d056982bec1c8e0dc704b38279c17320b530469827041b260993076683f7414660a2707138249c1a4e0cbb075d826ec17760b0707c382dec080e09c706dd8383414820d2104f48bd641cb20e9518328b194089a0dad10b28641449ca3ce59938828fc3c0a0fae9272cc3941aee1e85049b4c396133a0fff133282b7415ae045d04ae834fc1cde0cef13b085d147de20ba505c584e8c1416363890b2c1004133a0ae5052f87c224ccb370504ce8334c487208dd02418ece258cb0e890712825e419e227a105fc4c1961c4a0dc5081a4fe9615120cd306c2811141fc60ad3135283cec15f6096704f382e6416a60ce904c9828cc13d23aa5075c82eba4d4b04271e524ea9613d22f5905d785f14143d3ca586ce8bc941fba0be317e283d9c13760dfb020c82e625e4b0d931d9283f8c16a53b2585008259c1ece0f3b04dd82cec1e4e0dfb14b08116417320d551dec4f896133a0a5504ea811f41e993a25850082bec1df60dfb079d832ec13760b3b04c383d9c14820b53057885e925f8b0e2506ce82b4c11a63ac505a982e6413260d93077d828cc1fba0cbb04628250c164e0de705de82e3437b13ac586ce83f8c083222c5891c82d4a798b0f25075282e941f4a1ec90efc82f6c1c760df306858252c13963e309da2c35041f012b4584f98102c1be60a0b068d83b2c087639849ca2c262c1f160df307058332c17b6049b1ff849916120a3cd09d22cd11412460d9d0691822e4168614249a22c389415a60a25049184892608b09e905cc4811614c20ba107c04be161e6212a9048886052770b09cd05d68a2c43fa9238584a582d2c5b0b0df305058332c501139858f648ffc2530b08c51e644c61608020f310598838445d61368584c983fe24d0b098b07c5837cc1c160bdb07d585ee2590b113106ce4d216166208d10e944e2166a220a329442c2db413c625109042c234c1ea60afd0cd44dc1608020a89057083b8413c20b4905cb8355c17120b1706818373419a630f9157c8115c1262098b06c583e2c1be60ff3070582f6c1656091b024d87b241d3a0a9d1bfc83eb42d8137f98669835b41e660b331b4883c5c7bf30cc3050083a2413ea25491ce8885e4403221b105288114419921f29162c4abe619a6093104c583e2c1be60e0b05ed8126c3d92162c987cc3e945ef22d789fbcc2fd45ab12f798669824c44ef3098b07c5837cc1c160bdb024d858b25af30457075c82ae41e2e049718bcc330c42f309f5100c8294408a22118933cc1034539223d8953cc334c1d3a0a9d07d68678258f30a0106ce882e41e76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d07ff8235414fa0e5507fe83e041c7a0d710684825341319244b876583c6c4011284b85828ea2a60970e6b16c2835aa7f17040104ce8e62c19ca0ae506f782d7c1daa0e6b06f982f6c3d922f2c9cc5cca2c1e6e0a77131c4862e1d3a0a9d06f6888726d17040b08408a822751708f31c308d96265170a8907128334c7e3a0d8505c283e14088a0997050782fbc163e0f8902248274c1ba63c9306b9823cc174a0fa505cf810bc1a060e851a198387c73e6099d09d1827cc1be60f0b04c58252c14560d2b0555811ac1cd60f5b188483cc409120dd514248b7cc162a1b7f045e83cf41eb12df38b548105415d21d049cf9c26745ae609f30485837cc1a16098b04a5828ac1556046b073583d6c1b36048918848a1244ee60ed5053e83b741c7a0d3d073c49dce133a093d0cde83d8c2d520ae9073c4b5ce6366040104ce8e14c40e60f81050a8c42412220ed506f983cc414fa0f6b054d8362c1dba0ff3051e83bac136a0b95069a481ce133a21091549837cc1daa0f2b075582a6c127a0edd1d58839f41f7a299d051c835ba6367040104ce8287c70a620b3076a824f471660f81058a829ac1fe60d8b06a58d82271670401046083304521120b3820083894133a2a93053e83e041c82310906f982a6c1dba0d3d051e8c4cc4c660d4a9899c38941e1204890e248362c4c670ff305958b58413d20b4506618ea847241343386818d34c13e6090b06f98342c1e16098b04a5828ac1a560e6b072d8366c09120d7105b883ffc1e6236d30dbf8eb4c1baa0e151ec14db4e175a0fe51f844eb4e133a1b7f13c1829f41dba0d3d1c584d34e133a3793050f84e8c70a630b104a58352c16960df307f98282c1d560a9b024582cac17160f31132983b5414fa0edd069e828f47bf22d609329c1004133a0e15048a83b741f020e91073e827d45f61385386b582dac14160e0b05c583d2c28c9379385d683f9427463593076a82dac1c160f4b18584d64e133a0a7d02008267455260f8106b882444340a0f31069e85112552704010510838843d713c938712826741ffe2d830702826941a0a0905058283bbc085e0b9f07798340c65863813059a8850c1a360f1b06f98282c15360d6b022d8c3c444260fe5076a829f47fda0ffc9109c387c629a220d13d683f8c64853813850f899e463c60e1f110683f8c533a0a9906b78dbb4175e318506c583e2c1fe60e0b048d8126c734131e3820082674121a326304a582d2c1e960df305058382c15160e2b079582a6c1ab60b8b078d82dac6dfa0b31074e82a744ac60e01051083b541c2a0d0d1f488cc224ac7040104ce83ffc1f020915076a829f408ea3681068c8270c147132638200826741ffe3a2310e18d28c1be60f0b04c5828ac1a560d1b05cd8396c16620f31074e810444f060dad04fa8e74414420a7d05d383e041ffa0cbb072083844087a0947056382ebc132a0cc305da4d28e08020a1b054d8b48c66460f8b07058126c153a0ff107c08245439893323820082cc44b860f309691c10041a120d7107c0826741caa0ed5070a82c341dba047d06664e88e1c4a096b06b583fcc1416048b05c582cc41e6235c30684835c436fe0d5918c2835bc13ea39d1058c837141246298906d34d70e080225c3821083e041c223df905d74870e080236fd06ea82a6c122a0df31c3883e02658709f305f9837cc1fe60f0b04c58252c14560d2b07358386c1a360e5b0745824ac09560b5b074e82a7442860d6d1e218375413aa0f0d0e6d4850e166a2e11070f8c534441a0fe314b68c90e533a0a991b764f10e0802099d07ff835b416620f3113c1829f408ea0a21068c8e2224f070fff076a88fc41c2a0e911ec1c3ba449112d839a7e8287c790609f306f98252c1cd60e1b068d83c2409120e9d054e835b41e1a1cc49e41cf00c085e303d1d818448c6162096b06b583fcc1416091b078d8e682760709fd0bb282ae41d720d6f05d78d80c173e3659054d837cc1c360d1b15ec83a726c070e2507798c2c41c3e299d067c89f7278070e2504a58352c16960f4b06f983fcc14160e0b054d8246c17560f1b05b5845641d3a0d6d1b7e8d964173e042f077982ae41d720d6f18bc82eba6dfb040104ce8375413aa0915070a83e0412aa0edc9a7ec3894133a369d070f810bc2eca0ab9075c835bc175e2f5d1ade8114c1de60d0307428a67444ba0cf9187883a74153a387d1b588e7741be60b4b07a582a2c14160e0b05c582dac250633709c3ec27cc17e60df307f98262c12960e6b074583c241baa09d505f8812d46d0209309adec2e7c6cb211dd074e82a74657a09f306f98252c1cd60f0906a682752657b0e251b58837cc15163bdd0784812241de20fb1181e880f444b2042705138249c1e760cbb04dd83a1c1f0e0a87161e83bbc1b8a0b1905028384c12a60edb04ed8282c1c160b8b05b5886741ba92c3d8712833e414f20b4504f4835e2607b0a850712480f64fba0b19188687c047eb927dd9cee83bba77bb099d05a583d2c14160e0b05c582dac25062e8c9ceec100414020e2507848122417e20fb107c082d1413d20e4109ae83cec167604870520829e41e320d791f3082e627ebb0b191f464bd7608020a9b074d8366c1be60ff306858262c12960e6b068d83a2c12160f09074e82a74433a0ed507108da041f0209110498489761c4a0b9f077983a14533a205d06f98252c4c89205d84ce838ac1d560a9b1d5883b74082a2645020483d2c15f20e0b048c82dac5611299d877782c644419219d820082854096a18889b4ec10041fca2e11068d83c6c1be60a0b04f982d2c1ad60f09024483b541ae212c29f8ec863408a63eed1a8e898e2763b0ad3050e8264c14660f2d06f18234a6a3b099d07ff823741f3a0e5d065f8f87653820ba507d28618c38c62d3107fe4c8766fda3c1c910ec2fb423513c1d89aa87b5409121311074e835c41e1a2088900ec378c42c13fed851e82e5439e937ed84a582d2c1be60a0b05ed83c6c3d921ce696f6c332c13960df306858346c1c761ec9054e4fbb6121a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x479077a8e61a79af3ddb103d87b2269af0d9d05698815c1d460ba307d183b5c16ee0ccf04cf8377c08fe0b7f02168e25c1c4a0eaf068183a1408f20b53077a82d9c6bf60ebb07d38b29c167e09f505518128c1986092304b782bbc320a3cb5113d4815e562e09fd06818b214084e0f3b06d3810bc7b2d2397877a895ea7b2f0aaf071b82c5c1e5e2897065c83e94165e042d051782bdc712e0ef51b1d87114125e0ab90661827d435fa0fce9c4bc3bd4434d2897851782cbc15ee042d077a8d7ec6b4e2dfb10e14ac5e1c4a2a17065c811e4085a042f071b82abc162e0b2f079783bd46bf60af705178b7ec62b52a17989383b346fce04ad053f8e05a682f0b95197383b52702f0ef510c34a05e15f609fb079d83aec084e1da89bf3c3bd473ce0985074b82cdc1c1e0fef068f8127c1b3e3ce69cf3ce69c1d620fe7021b83cdc156e0bb7053b83ddc79cd2ae792b68100265cf0bad07f28bd9a79cf35fb1673cb7ec4af534e786f9827cc5bf538e784ce83ffc147a0edd084a83ff25ecf040104ce8334c1ffe35d1057682e541a360b1b16f682b541be60ff304f58286c1ab60cdb05ed82f2c1dd6041b046d824ec3d923c0707c083f0417820acd073a82ecc08fa0dc3021983b7415260b63051e83b1429522b4896d3c7b24489535a7873587514262139a792938fa9c12c234a690d3cd7ec5bf53ea784ce8334c19ba0add07e982b5c1aee045d04ae8bf1a594f39fb1bbd4d29e08020a8906698d49c13620db1072483edc1a12094b05a5837cc14160bdb078d87b243755352797d68fb2a4a4f0a5704db83efc744d312795138295c136e0fbf021683bd4744f264d150d4a89e1dea099d066989f1c19ba0add07e982b5c1aee045d04ae810b45f8f096107ff8f8724f8f0e2505168861c5b8e0e3707428cb1a5b8f3ac7058b83cbc5436042f1afd810041cc20fa1057b828bc1f013ac7871283a147f0d32c7820082a247f0e09b106d882ec414920e49059b83edc16023f071683826841d6e0d0904a58352c16960df307f98282c15160bdb020d82e2c1e361ec9153c83a74153a31c106d6827d408222ed1152c8adb4176a08d305f28118c13193f8782008b61c1fce0437079b82adc14ee35fb12b6895ea5b0f3c8704d08a86c730f0a8906a483a5c6e09218782008395c1b6e0b8f048f8397c137e26391afd895b2790f3f0705448821c1a920e9704b08dc12610f0961198d4821e12c22a1a9f83c1004151209b105d883924166e0fb716838841c1d6d2d0785d683f9475120a8d0f6484b841fd5210784fa8ab6c14b209f5156d8fb4456da1191104283672780f040105448267419a60d4104a0836341b6a0933071e8a22408660edd183d83b0c0926391104644b7ee408a04009afdc102c52e2368a9cfdc1004133a3c3b131d8d1c4172a0aed12ed83b5413aa0e15048a83b741f7a1f2507c083d4416620e7507d2827ac3982218a9bbdcf9546af60b7307b983c941d4a0ba507d28be126af7257116ed495ee125a219a9cbdc2b4c17aa0b4707a38231c5cf70f3b075d826ec11ce0fa707b38dd4244f73ef1116d8c61258f70e2507ff83d3c1de60dce943dc3fd44361307b87b8851f240f70401054482f6c08760e3b06f98282c1a16098b02058272c166212a907988acec119131bb8a7c82b4a43770ad306838239c710936bb86a2837224d77264507898c9846e6132bb93bc8334a45770af512264f2ee133a0cd3068982c4c08660a63076e4c2ee1696233a905dc3ffc160a09fe979dc334c1d3a1d91054e4ecee43b61f00959dc354412220f80919dc3f347c613d3b820082c6c1e361b6909aa83fcc14162ded052582d2c5fa9363b84fe880ea4c770e6b06b5837cc14160f1b14ed4f0ee1536099b06f98282c1a360ecb021d8f9c24077099d12b88913461e20e9d054e857741be60e6b15b84f76e386228da96edc4c44553636fc92edc3f94172a0ed494edc23d4493531db84b183b7243b708e7057383cec1d760afb07138f74255b70afb11b6827ea45b7098b07c5837cc1c16049b0e734e36e4e6239d0946dc10041512275b1f2a82cc42552235a93adc10041f0209111ca283cc246b70a2106a883b5411921fc51e444e56e133a0b5d10cd4c56e1c4a2f9b023c836e41f720b2f02178a16c1e4a0ea505d289a1415ee0bcf1a4283f3a50b70af705e783f3c728a348497cdc38941ffe0b4f054f82b7c1b7e04af04dc82ee411de0a6f1f788c614796a394490cdc3ffc51360a9f056f836fc1afe2638954dc26744ae20fe50e7a83b54147a3dcc924dc332c17b63e70944dca46c5a36331b1d8d898e41ebe0ddf150d4ec6e1e060b7f150d4cc6e130a0f1f04cf8d06a5a370f8f068f83afc08fe2c6a948dc389408f20b2f1d0d837bc16be1a7117964e86e085e276c950dcd06c130a0fef068f8127c4c71341b8500838941b3a0ad3163583ea41ad20b6904748345c146e090f078783e3c089e094f1bb582434643a20cb070282414160a09fd020783bdc1b9e0b99077982bec1bf60f3b04dd82e1c11ce0fc707b38ec7442b2201d07fc4ddae131e3cc51db5c3894759609fd142583bdc1b9e0e8505cc83bcc15f60efb079d832ec130e238513228103c1fc60b790d5e8399453092c6b85448389419a63ecb025683ab4135a095705db8363c14be095f055f8c9c41a360b1b078d8126c1be60ff305058382c13e60a1b054d8106c16960d6b022d83e2c639637cb045f884ac61e21123051f83814134a09050582827bc165e0e7f07f18340c1de62679110682c6415320b6f1b768c6141f5d212b8712827f46cb20b2f073f83a141de60a0106ce899145b9a3e2504f7888341c822011054c83a64087a1c009be5cdbf46cb23e2510a584e22679704010784812241ae21c4907c083ae40842129a98e5c2e941f4a14649f65cfe2c123e0e5f04df898e27597040104ce8c12c48960dd504ea8282c14aa0e5502058266c74e120cb82008c8746fda0ba509888da2c1baa09d51b7e8245415360f8106f9838841a36156706844852e0802) (ReplayFast.packedGroup 6 0xb97072b8d7fc162e7a8185428100415125481105f82a041d024281877082784b903096104988262c96025880aa40c2a5c610e0b03111f5e20613424e00ac40c262c17160f8b06f98282c1c160bdb2c805fc0608020a8904c08360413620db10724825241f6e096129805ac067b5e31daa580c37cc15363658a980c2c141212094b05a58232c1be60a0b068582a6c17b60f1b06ed8a77ab2030edb024d8bb7a92030afb08e28ab6aa2030f3b075d8239c1f4e1f013700c27d467b14e01866983ffcd4020bd307e982b5c417e0afeb500c3ffc73fe09fd069697004152e34bf054f570061ffe21653c008235c169e0dbf06bf8eb2af0030b03020082a244af60ee104f082d241aae093104c582e2c1f160df305058382c17b60edb024d889fa6bff040105408f3fa73ff2cff05e689bfc141e0def058f8e67c143d26ff820088594489e0a8106ab8f3fe733e0456967fc93fc179a2f7e927fc26141d2e0e0f07f78347c093e24be97bfc100415123c7f054083a041dc209e106a482d241aae093104c582e2c1f160df305058382c15360bdb076d8126c6cb2227f85828bb7a78ff0fff13df82d3c153e0adf06df835fc41761c950dc18b4fc567d27bf8712811e46d7e29bf105f812b412ae0bb7023f894fc4a4d29bf84cb83cdc123e099f129f895ea6d7f0f57073b8b2fc16760f3b06d3827d426792cbf8f24895ea697f0b0312bd492fe179a38bf85828a2fe1eaa37de985fcb7ec6df920bf939f8277c1eaa3ede9b9fc26843e11273f87e6880fa767f2d3f149f4acfe7a760a9d074e827b425312d3f9b458dfb4787d253f8f248675450f5293f9ca28912c470a0a0b02058ae447a763d91054e84a641d39223f87fa8a0fa787f2b910d2a84d545bda1419074e4a0fe60723b3b1c6d480fe1eaa31df0479897026fbf2ce713efc27cc0816090b06f98282c1a160d1b056d810ec1b3629df9b2c8bb7a63bf358f06ff8fb7e125a3ade976fcf0bc1aa536df9c37838b455bd3adf84b08a26a55bf09611cad4cb7e1ffe0b0504828ce7c51be0f8f1a37836fa51bf375f047b8275c087e0fcd12e04dd7e1ffe335f057f83d3c449d335f8500838941b3a0ad31ac7835a416d208e906878113c1a9e0ecf020783bdc08f20d0305cc82bec1df60f3b065d82e1c11ce098717cf828cc1f8a368497cfc3894118a22c893cfcd63c1f3d3b9f9ac7823da573f0af51ccf4ce7e1ffe2f1e91cfcd63c087d3d9f87ff83ea4169e358f04e74e67e08020a8907aa8a27c1dc209e105f08352416920e17056b8acbc255a32bb1b2c88cbc134a0d30944fc3ffc5dde3b1f1e8f8bc7e121e0a9f1ac782e7a763f0a0107ff811044e5e0cd69e8fc28041c4a0d9d07ff8bfbc1ad20b69047483f5c146e0d0f07c78113c1a9e0f4f056783b3c1dee19751226811e4365a330f04c78ab9c76d52fef87ff88fbc15fe097706df8913459cd23ef9d978d1bc6b1e246f1b978febc11ee0cf704bf83e7c4f5d2eef85448114c69de0e4904a4835dc255a0b0504b08503269df30ef048783e3c159e2dae9877c3ffc4ede0aff054f836fc415d276f95b783c7c46dd2b6f91378f9bc5b5d236f87128f9bc44de2daf04c28247c133e042f023c8c9ba7cdf0cd305e983f4c12c20b0515ac8531a64df09611cc5489be64e2238d1a738346a68df358f073f491be6b1e0dfe9c37cd63c11fd286f822782efc40df358f04bf4febe1c4a358f023c826ba4f5f092d067a896bc651533af84f48a6ba475f0af516bb4f6be317a0cd296d7c33d47d5e25af87548913455cd29af9fec82964767628169f57c33d4555e13e1101d865d46cb12aaf84ce8332c1d960df30505839ac0816099b0cc68d964529920af84d488aec5bf6195c9b97cd63c19fd272f9ac78375a765f358f05ff4acbe1ffe222f046b48cbe133a12ad1d178354c12a60b131e5d83b7417b60415059e837cc15d609b49d17c334c15b6152d076d488be6b1e09d69e17cbcec12a52c2f82298cf3c5f9e324f0500836741ad20b6915e74bf3e15a60afb04fd8b9ec1bf52bcf85cc83bda679f0b751927828041b3a0fa906b482da41ed20e1707eb8243c1e1e0f8f04a782b3c13ba0dcd077b82e6415f60dfb079d826ec1cce08e707b38234c1ea609a90712891dc1416040b16fd827d4151e2ca71e6b8263c157231bb04f182fdc1f260a2510dd4993e16ea0cf519ec82a3a649f09a91ac74893e1ffe358f046b825dc5fed244f87aa895ea709f2b910518838c413e60bf30205837cc1fe60a0b06e58346c08560ecb021d8ebda6b1f0a010712836741de6280f0472827941bca0b97065b82c3c17de041f04af8357c11be0cdf05ef83f7c1dea3f0f023c838ba7e1f370f06fa89fda6e1f0e2507178340c1d0a220e9987c3f94682e2dfb1b7e8b76c1daa1ec9052a82f6c147638e706f98382c15d60d1b067583f947709220f96078e5ec4fed2c0f87668ad14572226389c07cab9c7315280f9dfb82d5c08ee0f7f17fbc3bd41eaa27f784b0895ea77ef0f551e3b4afde798a049d068d83c6c1be60a0b04f98332c617529f7873882c2263ef040107e0828241c9a0f8105a082a3275ef0a89066987b2461ee049d04f683bb41192043307388daea61ef0a8902368670c63112f77820083c7423520df1071482c2417823b449ebbcd7ec57212d778516891345722367705d6828b41d3a244d1f2a8f4ea6cef0b7307b983c941d4a0fa513428be1278ef34d707e68258470ed2477821d8b69a70ef0e2515db8365c116e09df06ef828bc08f20ef5150d4aede08020a8907128b75c13620db105248392412920b3706db83edc1aee0b77048082c041b120e370681811e41dea0d0904a58352c16960f4b06f983fcc14160e0b054582f6c09160a6b05c583c6c16d61ec9074e82a7419da099d066982b4c15da0eed18e0810cc1c660a6d074883adc1d7209f505988e74412a20da7079d83b1c11ce0a330511835d41b2a0ed504ea824f416292dd784ce8334c7dae0bd307e9811741dea2d349f6bc8e5c1c4a0fe7072b83b5c162e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xaff1127827fad3c33b9f1a3792b02e3c309cd3cb082dcc1ee608f3079283a94174a0fa502328f67cba42339f287083f5c1e1e0f8f04a782b3c3bf21ec905ed83f6c1be60ff304a583fac1a36042b26b083474163a69a115fb543861ffe7f611c37835fafec30ef53bb08ee7c68de20bebbb0c3ffc15fe0977056f836fc6bf61ec91bf682f6c1fb60df307f983fac1a36042b26b0cf3145eee091d18fb8a7dc4e917961854483ffca0c20f4904c282a5c132e0d37079b8283c121e0def05f78247c163e0f1f054f83a7c133e70610229826a41dea0e250582810bcf1020479223082eb4f5020a1ea230c3a741a360df304f98ae445561706184d48ce7aa0c30a89066983ffc8b420aad07568295c136e0d8f07c78297c157e0dbf07df826a468de049d068d83c6c1be60a0b04f982a6c1ad63659077a8c2fa8b4349a107028369465bd69a19c278f5da934309a907ff93a841fae097706bb8ee7c1dea7f00a750c3ffcaf825aa1056b82b3c95820afead50c3ffcc5420fa9050b92b04169d62a187ff9c884ba424f21056f835fcbe420b35077a8d7ec45b637ed15c88695409120ccb0738837cc1e1633caaf90c3ffc475e093ea790d6c841a1e0f0f02278253c86427620ad90ce1bc6b1e239f13cf881bcfa42432184fa9b482fa432b9f079f574861c2e2b2eb690d5884aa422b2f25605548614020e2506ce835a416d20e1707878253c1a9e0dcf3b1083bdc08f20d03248082e62ec4323af0547558861c4a5a2106e783a141ded5a219ac783894150a09aeb910c26741ffe742107ae8355c129e0d7f077a89cfae8430ef50200826741ffe4021067282b941b2e0f5f056f8dcfcdf814021969f8100485020a88b7e0c3894db821d513ee055f061b3a0fff06ee83a8c1dae0ccf06ef82dfc1dfe3b2f26e08a2fafb8309fd077a91d02db831311056a53706cb8279c1157393b02cb830cd506fe89d62f383099d04f98102c12160df305058342c15b6043b06cd9ac041aa54ec196088884412a60d5316f08398c1ac626d8b560c3bd4717d4ac1877a882fae5830a89066982e141f0a0a97079b8283c121e0bef078f8267c673e68c115cf8287ad1830b050712810bc1dea5481024283bbc1e263731135d826ac74122b90b3a0c3bd4f1014741850083674d302654107d4835a416d20d0f07878113caa820ef704fa924041f3155419ccf82a3aca830a0106ce9690411ca09e506f2832dc161e041f04af8357c9c82399f022f5390613ea7a4107ea82d1ca2020f46bd20c9f7c701d5a41b1208105c122e0f9704ab8ecfac4834c410758810dc156e0bb71d9f53106c8820b37068f882fac88358410256836dc417d5841a4208949c8b014841871290e04f302458104db8363c64e20d1b024d82a141be60e0b04f983e2c447e0a3f15c885aa41f5e0df519d750e06145e0b2f071b956041a5e0af7169f55606121a0af7149f51606fe0220bebcc0c22dc14be20beb4c0c100415120e25024083a0415c20b4907f38385c1d2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x36deb548c334cd42208f33c4882f4c15ae0d77075482c14298e0adb06f9827cc55ce2b58bc48c2a2419a67b11055683ab414ae09b707aa9a84411e60ea9024e8346c1be609f3077a8b39af6236a11075482c1408020a893888918441dc209e13508823cc1dea5c80ba88c36741ffe0bdd05cb832dc17de095f330883b7ae2230a8907ff829241fae09773508834b4d42208f3077a91602cc2309a9256051846d42208f306969ab02d4230fff07548ce7c7b3e5d2114379978414020e2506ce83ffce3c20d6905b483f5c1a1e0f0f07c78253c1a9e0f4f056783b3c1b9e098f163d83bdc1a06047907428b0bc17320fcd059682bec13f60f3b075d8239c1f4e264f37008b39c489a0a8eb2f0c3ffcd3c2) (ReplayFast.packedGroup 2 0x1a844179a0fff37c883ea4142e0bd705078363ccc220b4eb7c8c3ffc97220d97045b82b7c13be0f55077a826a47dbd4b9187ff98644130a0997069b8243c123e0b1f054f83a7c1c4a6a110229823ccea22042f023c83aa4ce8272c0b0c8c3ffc9d220aff06df835fcf6214e91b5488355c1f6e094f07aa826a41dea)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 40, 65, 73, 87, 97, 152, 181, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h40, h65, h73, h87, h97, h152, h181, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b36 b43 b48 b76 b90 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x54a014a872541928092a0895802507c541e2a07141ffdc3628162a031507fe0e8a8345605140915008a81ff0785783850185437fa0bfc03fd0efec1bf8342a05fd050a010ae1c140c15020a867f0205609fc001500fe87bf03bf7c0df835fa0afd017e0e7e833f604fc08fd007e87f903f9703f20df282f9407c83bcb06f202f28679413c803cbc3dc81dca06e50fbe07be86b96077c1b7d05be82b900b9701be0e72833943af811cb06be007287d941ec80ecbf0db202be82d9432f806ca097d805f075941aca05641965c3cf81cfa067d0d3e053ec04f838fa0965063e023ef043e003e87ef402c83cca0e65819903ef434ca07bc1bbdc1778077a1dbd06de02dec04c8337a1c6506320232f826f02194037a00641ebd075ec0d78357a0abd015e0fd2e1cbc0fa503d286e902e9603a40cbd0ed2812f03697816906694117a09a401a5005ec3d483e7a0ea503520d52e0aa402a50e5283290129608a400a50f9283c901c97f0d92059280c943a481a4a05258249004943c4a0f3c073dc1c480c4a1a2505120112c3848184a042504120012f0d9e0fe283f140f88378a0bc582cf00f143b8a0dc4033dc0b88338a09c500e20f62c3a781d8a06c50d62069ef814f024f4158a013c1e3d071ec0588398a0cc5031e0262e08c400c50d1e828f008f61c3c1f45061e83d101d1786d102d14068a1d440d45021ec10780a8a094500a20f22e0e44003d0322869107f760a4402450e2283f701f77e1bdc0c4505ee80f707774088b04220022837743f081f0b81e10177433ba09dc1b85807702e143dba03840d85e0584198504c2806103b743d0b036e074281a14350835bb82a100a14390a0c84048582210021415ba1f0402ddf0e6e078281c143608160a030587410341419ba05040905c020809ba08dd0f02006ec1c080c0a1a0505020102f0fae07ae81d7436b816ba035d875703014080a08040d5dc0ab812ba015d00020f2ec1cb83ff20ff9032e0d2eff03fc0dfc8297417f004ba03f9877e037e40bf21c5c19f9c18b808ba09f900fc042ec3df01df206f90d7c002ef057c0e7c833e43f3809f208f9803e03e743ef20f780779c0f3836f20b7901bc0ebcc3738173a039d0ece06cef8167035e40af2199c197904bcc133802f2019d0f4e074ee069c1a9d0f3c82a7039e6029c1c9d033c8327012778227069e414f2009c1f1d013cc38f018f20f1d023c043ce00781fb907dc81ee01c761bb80bb90d8e80ee076e7e0db805b90cdc826e07ae4163b075c055c80ae439701973812e002e41e72031c1d1d81ce06ce406721d380d39e05380939009c878e034740a3b071c048e818e43470023b8787028e404720c38043987f6038740c3a1a1c0a1df01ec06ec8176433b0043a09d9807607b64383a0c1c0ed9c0db0083a1ad9056c040ec00383fda02d90e6c066cf07f6026c823640fd801b21f5983d601d6436b20b580359c1ab00ab2095900ac0f2cc1cb00cb21a59052c012cfe1c580c59022c821606fb400b305f60fcc83e640f3007db86e602e6407321d980d9981660666413321dec0199e0dec1e99074c81a606a64153302f6014c867b413d803db8726032643dda0eec06ed81260226401321f181aedf0576078c80bb439d80e321b1982c600c643a320d180519c123019da04ed04760076c3ed81eda076d0db605b6f01b60eb6835b402300ada1e198386065b412da02181c19c18300832081900b60f36c00303fd20fe907360336fc0fd037d20be90d360536809b603e81de906f4817a007a70e360f7483ba40dd035d30636057480ba408d810dbc39d000da0ce902740474803a61f680b6901b487eb075a707d606b4815a432d00f5b0dd604b4805a41758075be1e680e690334869a029a404d30e340634876b41b580b5b866b026b4035a1eac0ead81ab011a410d200681fa9e0fa807a905d486ab02ab43b5301560e56832b409581b53816a066a4135201a81ea9822b002b41d5206a81f2dff0554079681cb4055039520ca9812a022a401521f281b2dc1e500e520b2d01960d94c3a5816520d2d01940296f0e940496804b43c5802521e29838b038a40c521a280a29c04503852062d0d160614c14580852082900140fe4f808b03f24385a07c81bc905e4c07903b920c2d021602e4e09c801c90f6483b201b261ac80ac90164820b000b787f303f340f9a1bcc0cc90264c119001921f4907a403a4e0bcc1b4905a480d200f361d480d4902a4825200527e1e480e490ee6819206924149301240e248312408901b9b8212001243f120f88078986e200e240b9a19cc1d89e0d8809cd02c486620262403130f44074481a2435101513807307b341d9a06cc1c89832201224359a0acc0889f00440f8486c2406103a1205098242078241c1202cc0609c341014121c090e660604c0810199a04cd04660066f04040fa683d340e98369a000987fc01fc437e20b4c034dc17e007e21df10ea602f8c33e013e201f10f780778fe06f01af106a680bc0153411e3007804a6805343c981c9b819306934149a024c1c4d8313011343ee2084c0b71e0370004d0fc683e301e34371b05c601c6875c43b180ae3865c079c41b1a0e701a71829c009c438e20c70058df0cc604c680634176007621e8d83a301a34351a1eb00a8dc1d600d62028d0e460d58c156005620c8d02460446f00460f8683c340e18361a073182c306cc41662030c0331c3a601a62053104980e86c1a180a1a090d00860f06fc1c180262060d0d060506878c6020c0e310318868c028c701180e18830c4086010630fe807e881f4437a007a3c38183ba20dd102e80ce88274601d00c0d0206820307b4700060ffa83b440da035a3056801688734419a01febe07f404d10dfa82fd0234407eb0efa06fa803443ea01ea381d406d4416a205f40351867d075441aa205500151e1e500e510328827d0694414a300fa012887bd41de80deb87140314408a200501af587e402bd41f22079002f5fe1cf40cf50dc882e4013d40723047a007a87dd43b201b23816406644132201901e9183a401a4435220a900291e1c900f7503ba832406dd40923044805ba80dd43ae83e2383c401c4436220b100d7580c4074440aea0d100511f0cba04ba8244402203c220175879d038440c220e741a11c14200cea1a750108053ac04e838ea0c75023a043af003a0fda83ed40f68376a0bb5870403044082208100011c3fc01fc207e10df001dac3b681b6a05b50cda05f0fc07c03bc20de102f00cf08278609b41ee1077081b806b87057001708738419c009c3047000da803843ec01ec3c0ec036c20b6101b00eb087ad60d600eb502b081ad06ad704b0055a8058405683cc30e5a0730832d40cc0096be08b400b50f9a83cd01cd4366b0d30059a8298404c038c380cd031843a6a0d340535824d004d43c6a0e340635e1a340a35011a870d030d4086b041a02308218400c03f4383e801e84374205a019a18268006843d420ea006a1fc3540006a02a10fea07ea81f561bd40bd50e50832801287045001ea802843e403bab07900390837540ba83643c33a806421d21069002908248601201e2104ea807507b57076a0710818843440144301100e1081b5435a81843e04200821001082b500b5439ab0fe0066a83f0409a811ab803501f0437820bc003c187d5077041b8205c019c1e0f5407550daa8270007043d830760036086b0416a8158380b000d543aaa1cc00cc181300230401820d540555f81d006d04168203401d4106a0c0a8012aa01550f2a04a0e01400e4103208690029060e540655012086950710783100295408820f800b8101c0c3b001b020581012a0e2ae1980098100c087a0031561a800455054080a002157c00a83f2a1c8107ca03ca86e560c800b95024082200020701ca078081c04360006030e800680876541b280b2bc3328132a01950f4a074a81a5605000901008087800380703000d00828040400352b0e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0b10a84e4a62b8629298f7a8c4a6449209c69094c782411261e6d1008888a412e60c8b05f58f14244531e09044982c2c3b561eeb0504858243e9a0cc916708284a5f931e09044982ab42d5a21c90b448992419161e3304b982c2c3dd616090f868284a43931e090449824a42eda0a090ec98da84161532c98400878242f56086b0635825cc3ee60cf30f398322c3e16160b050485824125216890f58823244d613d4985938771c470135498ffa8bc224a931fff0bb5857ac5c9131498fff82dac3dd62e498ede8204a6c931ddd0f2e499263c12338904494a9261a7632498f8d826ea44930b1b06834f1264ec22c4996f885b6268931fe106bc820c2709308dd0b014a1262fc208309824cfc243b8d204985128274a7f130c01051a82ed42d421dc10f204ae2614aa1e4099c4c2ab42d5a33e09ec4c77ec2ff63589858d8326c164e1dc71a844c626126a2ae11f44c79543c812e8986a8879026d130973058549a263bf617fb058d8326c164e1dc71b204b22614123489867887a0249130a351c44c326c2ff528898ad68bd0261130be10af08aa027e130c9b059d4bc2669c20b1b068382c9c6c821dc7064d82cec2ff639089a84c770c4a8215c29c84c30744ec216d91e048ffc4197a3609851a82f743cb93a098432829a412221e309104c215412693c09860089d842db23ff1051a87bd42f820ca10f204ffc618020c1d0b6a87b5477e31e5d15f8c20643c8133f18449876cc17661d9296f8c3004183a0be90ef48a7c63cba1e990f20487c61016160b04b9833cc17d60c6b1d2887fb265e30c0113b085b64153234f18bf48790249e30c01053087e843c8130f184848219419260ced0b6287b143b1208490b348345246e31fcd10884f5c6100208310fe885d043c421e8094b8c202c16162e9090b8c56f455622a711d3885ecc59613a719a188d1c254e30b7d0fbe8d0c4169e17b31a38cdec419161e8b04b985bcc2f561eeb060d8b4c26f6308010f04892c442a21609050487fb4125217ab063585a2412e60cf30f58823243ce6160b1358c7a043c420bd09558c311459620b7d0fbe82d3a59630b8f0bbe830fa49630b0b0f858222c12e61f730b7982fac1416086b0ef58b4c41aca1765170887fb25a6308931f1882e3c3bbe1fdf0bbe8c8c4187d3e31844982df43efa0b4f05278253c646317b30f098584c4dc21fec9a18c76dc3efa08f69c18c7ffc162a09e70f6b87ddc15de179f052f8257c2ebe25d11ce848f4618023b81063085e84500125d190808563a73a336d1054f4a74618021e410f308fb461a360b1b0bcd4db461802158f053087e843c821e9b04cd8791c180208650ac7833e414c21e41068d8226c16360c9b04e387c9c4f2133519e5087c2a46a30c010432879041a360b1b0bcd8271c6dc21e6090a8c78242c120a09066489946125216889d28c782411260b6d06b68f1462d1215ad0ec94d1461a36089b0f4d82c6c1936099b04e387c9c3c8e27919f0088c42772308930ed982ecc2eca1f650ec98d64617d60c1b04b985bcc10160b0b0f458ba462c123891050449a461a36089b0f4d82c6c1936099b04e387c9c3c8e36409c48c78243fa208310b14823242d112f118b3e87ef43cb9271190008790276231d911588c2f842d11331186b68df8246231ff51b204f44612e61f730645894461416086b1488c7fb45c2217ec9088c7a6c51023a109708c78243fa2341104184e8461a36089b058d8326c2c4e1f2716504d04616520ac90b444e04612e61eab06664c04611c616cc9008c25b43cda37e097f0c33e42b1d37e18f048224c135a1ead19f0c5a243b261e8b0b798306a6bc316110ba44978618020c1d13b085a843d3222a10b1a4bb862fd216d89b70c33e46c8126e185698eb863c661d929570c30743c6a093504ea88a8259c30ad30ed64d386183a093b04e38770c2b8620e193b085b6413ba0cbd0f2e49d8610ca0cf9056c4ad863fd21e5c99b0c23ac191a0cd30b014b5863c6a09350ae18770c52c308bd0f6e8797242c30b1b04e34f986138e1dc7058d8326c108e0b2704938a48244c316ad05568b1862d12176d0ec9491863c120ba90bd485a2260c30d6d0ec94818618020c0d05618271c3b8e0b1b064d8346c2ff61e41052a824d26b430cad0ff087fb45d4208b498d0c32b43fda1f351750cf5043f5536a184b982faa4d430b7305554ea8616360b269550c7d4c13461e5c9150c59543cb93ca18fb98282a59430c1d064987c4c2e2615a305d18828655821f529f90c324c2b4617d304a649c86183a1f130b8982e8c5381232186728f486154a16889690c5d243c8209db064d8226a524333c106494c48619260847052382c6c193609c70b1387c9c2d861f130b898568c7b81342186498271c3b8e0b1b064d8211c164e092718e04df061a061e5c93e0c22ec177615d9063c4cf062e262dc11ee0c7ccc3ea52dc1860e87c4c2e2609a314e0c7cf43cb931c18f898bb042ba61f529760c30743e2617130b6e8ab0619c61e5c9960c5b6c13b60b1b064d8271c148e2a410ee14a30611261eab05f5823345e831e6d0ec94dd063cba2741862a828d276830d15049287d4a66830aad0ec948d0612e617aa9ea0c2dcc1a552d418fc1879726a8316dd0f0249506183a0c93068185c0c5301214184b685a227c831dc314208570a6c831dc315208570a7483169b0ffd4a9063f060c1d06498797412060c430fa949106188617030fa94a106183a0c9304218290c3cba09030fa949e0610861e5c9dc0c30743cfa087d0f2e48e06183a0c930ee18570c16061f0314c0c79742f061f5290c0c20043c121fff048f8257c14fe2d009540c20043c12158f04278b40259030c01060e877a417d238009440c266c3c8d3081860082c9c3e4e0b1b064d824ec113616d9056c877a47a030a990f204b4063d0216890bb98e4063ee6168a9480c58b43f7e3e009080c7df4153d3e0184328324c10e60a730fa94e80618020c1d0b6c82b643bd20be9044c8326470031e5d1400c790460031e471000c266c3d35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b5586498340c2d860a4315d44f556163608471ec44d5562c86355892aac576410f13955858887f0252ab1dfb058d8211c164e3e011ec44d95660d215c6932ac200410620c210be84c9563ffe167f062787df42bbd34558b6185ee4167138558b618a1563e061f52982ac21941926084706238291c16361f1b064d87aec2f761f27120c87d4c148621589ccac32643cb929958ef487902632b1e910b44486561a361e409f4ac2c6c17752e95858d824ea6d2b1fff05b587bac3b7a0c12994ac25cc191522958be687c3a792b17cd05bf4b2562f9a0cde9a4ac27e42c0924958400820742e2a08950f4f82b3c3fc208b49b8ac57643f7127158ff08d1a2762b1feb19f84ac567cd2173a998ac2c94167123158600834842e4216789a8ac2c6c108d25158f6a88182722b1dfb148acea847c01311584008219411261fff04c78793c3b1e164f06a782edc191e0c670f478563c109e1db705278253c189e0c57047c88b142f1e08830ee6893943b421e810f3985dcc12e61f730ef98202c2f561feb19f887fb42fda22e514448aa0245cb1e09068482ca4142217d09272c20043c12286510b287fb42f56086b06358b99412e61f730679879cc3e16160b0f40820c43fa217410b148202242cb17651ac88cfc25ccb08010f0485eac18d609730679879cc1916160b0f4085a2413c208309432c7824112608ad18d2856b41592083104058582c12e60cf305f5831ac67e21d930ee68a6963cda17ec98d2c20043c1208651412825cc3be6080b058585eac10621fd10f70828442e8221250b04820243f0a17650622858a42fda0b4f0b39879b44c9221710bfa87e3c171e1dc30fe68c48456d12125843282f342f9a0b8f0fc782d3c181a085505be859cc584b1fb51a12c770c484b16071c12c7c6c2b8d28258400878243ce60c8b05f587a042d1233f10ee6820043c122ec5041887f445c2217410b148c7162fda08091ed4821aa5d8b160b0679831ac12da17ec9562c7d4c188609c29162c2e3c3c12344510a287734668a0973040585eac10621fd10af6877842fc20b2915404cd1610021e7305f587a0467e21de10ff68caa4106131459d508589a428b08010ed087a043ce6177304b987dcc2f561feb19f8877343fd934458432832b43d5a09ad0fc78fa14151e3ff90b398f804169e0b270f9385f34188a0b1b064d8c7e43bf60a471dc087fd44ef13e8584008224c78d2230504b98202c2f5639050ed087a0455020d730bb98764416e61f73138c85e2c3fd61d930bb687ca42fe217ec9182c782411260c8b05f58b18442093905841887f443bc227e89082c782411260c8b05c58312c2c961f4b05f585a243db21d930ec887ca458321db90bb88760c2e313ff99f3c87fd4437209c70ee382c6c193608470bfd89de455f23eb90fc28773463f326f9040588ce45df3097305f58cfc24df30801185c8782255f308010f6687f34169e17b30622880442fda23390bd5820c412e61de10f3987a024ef3080104d0876845d5220110f4087b343f9a1e7305a7825cc2f6617ab0bf64f9e61002089306498da6477020b4f04238291c2f9a0c45058d8326c138e1f270b2187fd413861f030fa9828cc3b260beb0ff58306c12e61f730b7985dcc3d161e810ed08a5c24373164317b44fae610021e090b2187fd42b86268915b48faa4169e09a10bd985f34188a2339185cc20c43fa21de10f408aa043ce6162904b982c2c141123398b058cca419e60c6b0bf6494e63e521ea50ec94a4e61af20c8e989cc7bc43b512139848482194115216a9068a498e6183a0c9305d18568c530122398484821943b920829068a490e619261f130b8989c842b461f3305238df663ea627d9864d87c9a77b30d7904bc85d3a67b30cc10b048c26413e52dd98b138349c1636169b068d8211c5db121d999548d1227db30c6b0ff64bb662e763c489b6cc2dcc2f1526d984c1827742db12ad98f8d834ea65b31e730bb9825cc3ee61dcb0ff58ba6271b316990b718561261b30847059d8f1227eb30c0106238791c3e36099b0bdd87a6c6ab21e409eacc220c16712d599c448771a6ab30c01053c8328410f129598f40825cc3ce521598bd2829e27cb31f130b898568c4cb30ae30fa94e96618661f52952cc274c3f560b730b0d4f166164e1f27058d8326c2c4e0a471f744c166183a1f130b898b28417460b270f2e82c6c2d7a093b13b04f6662db227611accc5a6456c12599852185e0c3f312999842382c6c2c4e28989f4cc78342c992e9999f8833926d331fff194c8793c16fa0b8e994cc7ffc2efa08fd0bef4b266153216991df84926619360a469c4cc2e843c8128998fd187c4a61330b730b854826611f20cf906474bc6612761e9b197849c661002166519f882fac2fd61feb040d825cc16e61f7306798202c1196177304a587f442fa21fe10ef087b643d0216210f5c4b0662c961f4b1db44906610ca1f03059287ce2603317ed05b68bfa27fd30c9b0ee34bfa63fda33110bf649fa610021e090ec8826443d021e730bb9825cc3ee6080b0b45820c42fc216889f74c30742e2637690f8949ba64e4215c29d74c33b42caa0ba30f898589c3c4e0b1b0f8d87c1c2d0e1d870f06829b410992f698ffa8570a6ed30ba313b4c5b8c3cb93b698f6c87ae256d309c70ee382c6c19360b2704938b2824ad309cd060b4e5a63b8629698ae18340c5a8121698fa8833d27cd3169b06934b9a63e36167a9b34c78241126082506128cf8264d30b1b04d3489a614c60c329e34c2a942d4a37e09a34cd12410723869860582dcc169530698f8d85a9c18653fa98f048224c3e8a08c506724eea63bea08be95d4c7d4c10c60bad06194f6a63ee61f0a96d4c2a44185135a9841282f842c7139a9840e8224c2dfa1efd063a4faa63fea2ea99e54830726d530c0d110449aa611261ed30b69878e26553160b0679831aa795309350f1a85954495316d50f2e4e2a63bf61ffb058d85a6c164e0d2716504dca674820d269394c300418c217a10f204cca610160a0b04b987dcc1916) (ReplayFast.packedGroup 6 0x16d89b01c300412120865060e8fff43e620cb10524879242c4a15e91b7e8b9f26007099f0beb8fff67bfa27fc97fec7cfc11062fbc93fecb7f42bd23cbd0b6f4cff62fea1dc291fecea843ea53dfd9b7e8b7f6110616de9afec202c2c16097306798322c18d621f10bf64bbf664d209c69b7ec3004121208650649858942bd22b7d0f8d832ec137608b9059c823842b8a1dd90421832642d8630490fac4adf6183a0d3b0ae387d64197a16c29abec58947cfa0d3a9cbecb4f4647a0b1b0f5d485f62b8e3e7d992482ce25cfb0c05053d859ec3cf60b1b0f8d8326c1176084705938571c2b761ea70f2e82ce476aa1dd897dec2194183a0c9305118248c132e16250af48281414f6167b0f3d82c6c3e360c9b045d834ec2b8e15bb0fac82ce468aa1dd8915ec271c3b853cbd86008242410ca1625169e8a4f411c21781045c826ec3e361f9b069d8571c2db21dc30506825825a7b0c1d0f88879c477ba08b8949ec3004647a0b1b0bcd824ec3d761f590b6c8abb47d39323d8600830741a3608470f208797412aa16630bee8351c3e360d3b0fac85c842db13bdd8f5d856ec16360c9b0423879ec6bbb2a2d0f2e49776175a22689ceec24ec1a760b1b0f8d822ec13761dd9059c49b7614f6167b058d87c6c1a360d3b125685b6269bb088306068770a71bb0c0d146ec215411062c24906ec20042c12395d0ba082f424ebb08010f0487f441062174104f085a242c520b2918e24e5763c121609050487ac42c521688972ec782411920a10932ec24242e9209511dce4c976180209c11e2ec25847da21e409a2ecc9242b8d245d8400878242c120a091e368788460692f9d8f10820226f3b1fed194e85fb2773b09090432830741a3616db05dd8211c2e922df10f2e82e94108616789f4ec5c8412c12e9d956c8351a6d3b081d044985f0c3f860a12994ec5ab4155a212c9e4ec20041182174d04044927614220bd09c4ec7fb4155a29a50ec948276652a38909f8ec5ab442812f1d860e8271c2b8e0b1b0f8d8211c1a8e1e5d05f48d476174617dc928ec271c2b8e1dc7058d87c6c19361fbb0b3d8249c2c0a0b130b71827e2443b0cc90b444f076683a1e5c960ec30641171341d84238291c16360c9b04e387c9c7c0209c297f6c21941af60a450bc24efb618321f11045c4cfb62cf223ed85a8879027bdb1e810f588d7b63ee2168892f6c79cc2ee609730fb985a2c45d93eed860e8270c3d863e0104be89b5255db0d110441822e245db0b0b0bd58feb43fd934ed86008346c11760bbb0f20857646ab13f6d845d82eec2bb20a7893b6c242410ca0c69053485d2246db1dd90f9c4f5b63d62168896b6c219412b60d5b058d85a6c164e0afb15364f9b668da0c009736c2c6c6cdb08bb05dd8dc5274db09a50ac24a9b67c020d149936c2c6c12b5226d8ed6877b278db1609199a8282268db17210bcc491b610ca1e250b388341260db0c931f008ab127f5b21510bf64beb63dd63d2d0af549eb611260cad0ff685eac10d609730fb982fac2bd639ad8b098784c1ac617230ec94fab616360b271b56cf8046c8126ad84238791c1636099b178c48ab6183a0c930afe877f43d8524ad860082184713128ad868d8226c3d360b1b064d8266c138e1f270f2388e02665b1ead183048cb6137208509e96c25cc3ee6086b0ff685fb4135a1ead1096c782411260c8b05f58b1824c5b0a7b14668a8b62cc60d049916c782410621fd10bf082ca42d11242d8449829ac2cd609730fb985eac3fd633cc9be6c25cc3ee60beb04358cf363fda17ed1ee6c7ab45e812dcd8ff6880442fd925cd8f3985dcc12e61f73040585eac2d1629109b66c34d42f5609730f154ab36183a0c930b6e8574c3cc52ccd8ff685fb4135a1ead16304a336183a093b053d87d64180a0c990f8c8797413f216470b4d831ea7a9b0c0104328324c3c820d1b0b8d8226c531a0b1b0f8d8326c160609030bcd8271c2f760abb0fa9825842b8615d90bd2830c414f1204d8600830743d8216c10fac832643e321e5d04fc8d5027b1b0c010b90834843eb22835063c4a6361a360b1b0bcd824ec138e15c30600830742e36089b0f4d87c6c1936099b0bdd82aec3c8e3e750f2e832643eb215e90f608576412c20c31063c48c362f9a0c3e9e86cd4543cb92d0d97aa830026a1b1df50b6f494363eb20939043c4a4363bea163e9886c77d42f1d210d9f4a8271a7c1b17b30fb28227c17fe16ff10b24a83661ea30189906c3074164e1f27058d8326c138e0a4713c08570a601b089b1006c9f647c013ff58b32825943eca27f599f88cb6417d60c1b04b985bcc161635f58f458cbd24beb0c0b1ea0832d253eb0cad0ff6887d62f56086b04b987dcc3ce60c8b0f858cbd610021e090b04828242b620bb11a9a4e3d62dba1e5c947ac2e942cf130f58400878242f560c6b04b9833cc3ce60c8b0b05820c43fa21de10bf082e442b2216890f3b823bc3d013e7586008219419261721069088c5418f217a5142a8576258eb160b119c833cc7db1387585c882db4735130758456830a240eb0c01060e87fd4186a1f2114e885b042daa1e0d0f2e85b742c9935b58535825cc16d539b5843282d1446e224f090dacda8412553eb584008782411261d93196c82fac18361e8104b985bcc10161e8b18ca87f42516b1e09040e821c4135a08c9055a87e5419ba175d0f094ccd610021e090ed8826c46a6b1e8105b885a22726b175704778fea43b960bcb0be5825cc3ee60cf30f3987c2c2c163c358b048f5c4141134358be68565a486b1f59043c8a0d62bd215d8981ac2f44119208709feac2694174a27d49beac5f34169d27d58ba4827e42ce2160499eac2c6c108e3dd5859388c425bab08710b044d7562d821e4092eac56d4176a17ad06484c7562c8617f50f614fb562f762ed58f8d85c9a6dab1f53136ac797449321f26956acd094176932d5858d8346a45ab1643118a4f35610ca0a430bd285b0c1a2a0bc70b4d82bea41ab17f50fda4fd56164a1f5297aac5c841a421fb893aac5c0c6fb1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1306a783004183a0c930fa98797453361f810f308e66e2daa0a3494cdc300412121e410ba4830041926178304ea828d416420d210b90876a4116609bc924dc5cac3d56160d05664c26e183a0c93198d8288c12461eb71df98346c67e5331b860082424192634eb04e38571c178e0b1b0f8d85a6c1a3616db0b1d822ec1a0e08470fa382c9c1376167b0b53830ec15f63e0112ee87d4c77d61e410ba488dcc54a53beb860082424183a0ced0f98832c43f0217890602828642bd21e5d0bc1859a410ca0c93068a8f35419661da505cc85b54137934eb9a6e87b0c7c020b270f938229c16360c9b0b4d87aec148e16bb18094cdae3cba08bd061a4f5ae10be1d7f1a294d5ae1212086506498a9ac165a1e37042f875fc51ba1673050a887ca54d70c0104848b72c70561f31065887adc2b021f8110558ceac7f571ebb04dd8deae16361f1b05938571c492533ab845c8286443560b1b053d8271c2c0a1ec305318d04a43570c1d045d8211c164e3dd30f2e8f8043d8638dd1ec48571c3e3616d50b3d830d42b1a16049055c2194183a0c15050a8251469ba09c70ae38771c2f8e0b1b0f8d8326c133608bb0423826ec10b617fb05ad87ce411721dd9050c879742daa0a350f30879441461382b86008219462963ecb050a8d374138e15c7058d87c6c1a3609bb160e879025b970c01060e87a5411be33a3156a8a454140d3ecb86008932c11720c190f208346c11360b1b064d8271c157623b29265c3004183a0c930f5d826ec2b760b1b0f8d8326c1a360b270ae3879ec3c8234dd0f38830647c020a2306824c52e18020c4110c589e2c4b2634dd0ae38c92410ca09c7058d8346c2db608bb06838211c164e09a71f008decc13ca257293c5c2194142a16e51a6e8a2b4138e15c7058d87c6c1176084704dd8fdca43170865060e8324c144609231985828542dca34dd04e38571c3b8e0b1b0f8d8326c11760bbb04dd85fec3e721ed50eec88b541469330b9e058c82c163608bb130585814476609bb0edd87c6c13360bfb04838dfca4c171e7b11d98326c2b75320b853d8ffcc2c093c0b8ae38771c3e360c9b0b3d8581c2ff637f30b024ffce3bf60a071bf9c81cc3b1a1fb49df9c2c6c14f629f299f9ce7cc1a9e15e9050285b644be72ad90b3d4e7ce49e20d4e94f9c28142bd20d4e90f9c219468a63db3048a8279469ba28ad04e38571c16361f1b0b6d822ec1a0e084704dd8bdcc7ee73dd31bf14bdce180209090f88822443c82174911b9c32a4155230130f6a87bd24ae70c0104848307419261f39045c8e3743bb20bad0bd687d4c2e9216430fb6832a43dea30e30f6a879742c321e409039c30046d521f21061a4dece192638dd113182eb43ea533b392788f122476735a30f9c4f6ce5ba63f33042a8964c18020c931a6e8a2b4138e15c70ee382c6c3e360c9b059385a9c2ff625dd1b54830d43ea61f21113187c443c813f338600821944b2634dd04e38571c3b8e0bc7058d87c6c1936169b0b6d822ec3f760b270fad82f6c1376167b0ec385a9c2ff60afb068a8c0cc7aa624d3052a85b0412693033848489f4c2e923ad306388ab4a4fa7086505d287764167215e90fc74f74e4ba60c1c96e9ca94c4b2621d292e9c7ce411721dd9050c89e0243a70ced1f69cd3745da71dc71b69c326c130e0c2c9d69c224418512ad38649825c4112208b911318201474b124d39729825c47aa528d38b60825c261a70c010484883543e2208910f2085d2460260d510ad487bd27aa7090904328324c19da2e530ba4831b42b4a1dd31a4a4b94e1926089104368898c3ea52a538484821941926259311b18d37268a70909064982cb43e5a0abf042a8fe4e2b6a0a070b038241c16361f1b04cd822ec108e15c70edd8ca4a4b273e01059387c9c114e0b1b064d85a6c3d7609c7052385aec652730130f6148a4e16360c9b05938771c49273e011a6e4e24e12120c930ae282b9c19ae0b770b77877bc10ca2613050a8263c2bd20b390f5d826ec16361f1b068d834ec49e216d89709c28646c2716630bee4984e69ba15c70f8d826ec167215e904c74b04e6d121eca9a09c307419260c430fc18db5260270c1d0fc18590c76c52fe3855087bd26fc70c010f9c822e46bc61dd9060c88fb27bc71f391a2e8770a6bc70c01060e85b0c138e15c7058d87c6c1a3608bb05dd8211c13761f39045c8776414320c190b3c879742b321e409871c2424183a0ca9055487bd4157a09b29db1c77643cba0a19059c48d8e138e15c705e382c6c3e36169b0b6d82c9c2d4e0afb12ee834543ea61fa51131822442e9122639e6a8c18c3e360cbb04dd88db270c70b270fa94a18e2b4a17489831c2194192608fb0ae3834542d6616c29dd1c57d46bfa083099d1c3004183a0a950f4a82ed26b4731d50eec4968e2fea1f830f614a68e10ca23831ea187f9417be16df04418f28c2dde085f046f8e28a794730a3055f85fbc3b7e38a38af48bd0c7c0130a38600824241926342304e28571415ce0cd70f8f857a416721ebb04dd856ec16361f1b064d8346c108e1f9b069d879ec78921f590602892b42e421e7104b04d08e504615e919e18fb0a50470c0104848238415c20d4904cb89f0e3e723e0115e1cea843d7533c38600824243e620cb10f2487adc7c020c05059382c6c14f53ec38600830741926274305118248c140a167b0f3d89b743e360c9b0fcd834ec2b761f591dc185b625e870b27058d88d0a4e872343058d82c9c2bbe3e0091a1cc10c18013d43860e8324c628615fd04418fa0c147d31439d218990c7d060a3f0bf78e10a4c873e830ecf4e90e10ca0c1d0649877f42ffa16c30b12857a442f9384397de8d80c3dbd30438bcd824ec3d761f590b6c8abb4770708b90b9087c4412c12383860082194183a1f690474833a42dee1f5904418d5f27d07090906498c20c2d8a15c505738335c2dde1f1f0ef7857a411060b391b7e8e5f261070c0104328bff4600608831b0182e04188216250af48cff42b8e1dc70f8d8326c1376085b059d8abb412c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa50ec8876e2615f088b197a482be19163d211797c224c17d61e1b0b998764a565f0d7105044ccbe12120ced0ada82ed43f920c6c9297c770c138e15c70ee382f1c16361f1b064d85a6c1a3616db0fdd8211c3e8e0b27052d87d6c1476167b0b038761c1a8e16a70bfd8261c124e0afb051a830d413420c01048483074562e24d7166787cc4196209890b02830144b761ddd0fda824642cc20c909667c300412120865060e8324c3ffe0ced0f20893c44e5208210b90830b45c1e210f04fc8e83c3cba095d0bd182c4c2fba0c85057185ba41a2a1f530469830cc3b92174905148a4e4431e1e65062b8293c129e1f8f0edb87a3c18ce084f0ac78323c7e1e097306a587dac140630890f1c4e63e3fd61e810fb985dca431f0c5705278253c3b6e3a8e9347c2dcc2b153a8f8fc787a3c18ce084f0ac78323c7e1e09730585858242b620bb115404fc3e10021e090f398322c17d61e810b448cfc42bc2320e9687c2004103a1f15064a823bc173e28c09087cd83c7c1f17a30b024b83e6ace09089b07c246461cd260f8b21831e2741f1f830b71826f2641f0893067687d242d5a08250fd8832443d9220d50ac5831b416e608d30fd58764c3cda1dec99fbc30042b021d8110bb8770c2b8e1f1b0b038935c180208650649885dc3b8609c70ae38771c178e0b1b0f8d8326c2d361fbb042382c9c2cf61d870bfd82bec692e0a35056085b0441aa0c050682827e44b761dd3111c8c5de3b4a1f5290bbc219419da16731f0082c9c16361dfb0f438e21a44ef0c4505a74f1de18023c370ac08ecdc7c021dc304e38571c3b8e0bc7058d87c6c1936169b0fdd8211c2cf616070ec38351c2ff60987057d8300410ca0c1d0649833b42daa34970f2e85f742f460c63061687d4c126a0ac10b6088354180a25bb04fc8769444713b37860e82c9c3e4e0b1b064d8281c2b0e094704e38291c3d8608bd0f2e878642fba1e750484856d4176a1fc912dd4f0de180208651eeb859cc7c020b270f9382c6c19360a7b0efd87a1c11360a471c2b89b5c3c813dd786008770c138e15c7058d87c6c1a3608470b3d89b5c6daf1ed50f2049b5e18020909060e87cc419620c050b0287774495124d7843283054142a16e50522825141a8a1dc304e38571c3b8e0b1b0f8d8326c1a360cdb0b6d85f6c3f760847061382c9c134e167b0b038761c1a8e08270bfd8261c14ae09f91a438815a70af0c01067687c847b8d20578600824243c823a9711cb85c442e9225bb104b48e5e183a0c9306768835455aa1dd30fa98798c18861d9d1c43859d43bc609b29d4bc3004183a3497048285f742d8230969a4bc3004183a1e190f608c25e73361e5c904bc30042b6a1fb50560828d412ea3ae6958bc300412120865060e833b43ed20ae9042b8760410820b9d187383054142a16e50522825141a8a1dc304e38571c3b8e0b1b0f8d8326c19b616db0bed8296c3eb6167b0b038761c104e085b0bfd8261c65ce09710ba4824144b7615b50fda832442ca238871d73c59d43be21da89973c242449ce17c904368798c120924e7867687ed4122223c69873c242452ce0b1b05938f8043b8615c70f8d87d6c2cf6160706028d59e12e20bc90be48835252cf0865053d8271c3f8e0a0513638770a4ccf0c0104328307411f21625103387da419d217f7050785c3c7f560b389033c2424192630bb18dd8f69c165a1f2d042f875fc7f253da7860083074530e3e270b4a87a5413ae08df05c08b72c468e0d1104488bd6c7a4e0b1b05938f80469ba15c70ee387c6c19361f5b0b038761c10b617fb1bdd828d43cc209711e6d4f49e10ca0ced05038561c138e15b51a6e829cc18d93e2786008242410ca0ced16a387cc419621eb70ac082624468e2dc7050a825141a8a20ab1a6e834443b8e0c9b042d85fec130e23c78f308f71e185a093496e3c21942c0a0c05050c857a4558e0b1b04e387f1c69ba26c78b39829cc3cc52ac7860e8211c164e1e5d1f008d3747b1215c70ee387c6c193616070ec38216c4b761fb50b6a834445ab52347853d8deac2cf52d47860082194183a0c9315c38d374142a259305118248c43f62c47053d8bbec16361f1110ca4b11e18022f870502830643c820971068d82c6c2eb52f87860e8324c144609230b024ae1e180209c70ae382c6c3e360d1b04dd8efb43c8129878600821943f020c4104c08a21c142a0d451a6e8771c193617fb04c38d21e19da1ed51c43c30b41869288784328ebec69ba1ec30b3985794122a0a731c838f804164e0b1b0efd87b545ba60c349c83c307419260a230491887ec640e1e071cfd8326c3cf616049903c300412120ced14f9829ec2cf61e7b058d87c6c193616db0bed82fec170e17490636856d43daa0d5106ba828d416421da89cfdc781c193608db04b8487ee112229f3177dc29ec4c160b1b045d4ebee12120c1d06498271c2b8e1dc705e382c6c3e360c9b0b4d8346c2db608bb0fdd8341c108e0b270fad826ec2cf616070ec385fec15f63a7b05118248c2c0a0971044885f243f693a7b8600821947c0223bb04f287b54146a0d2104848c04c6bc61ef5044882aa42e9137bb8649833b4176a15b504488a6ea47770865068a8934c3daa30d292ddc324c19da29bb8ee9831b263770c1d0649833b417fa17fd06a985e4c455a15c70f8d826ec2c0e1d870f9c856d411220c6c985dc300412120c1d06498243468760c5d0efe82ff42ffa0d530b9b88ab4138e15c7058d87c6c1a3616db0683826ec3e721f110448879042e921ed506a882bd268770c01060e8d5ac1a221f1104488f5ac6ab616950f4a8237c18822f5b1aed877ec452617fa9aedc28d4186a2cdb058d82c9c7c0234dd0ae38771c3e360c9b0b3d8581c10b638da9e6dc57a41a092cdb8bcd829ec140e38db8f30856d42bd2158d0ec6834125eb70865050a8251469ba1dc7064d8216c2ff62d5b8f30828d26ab70865184d83054142a16e504a28d374138e15c70ee382c6c3e360c9b068d85b6c2fb608470fa382c9c1a8e16a7042d85fec4bba) (ReplayFast.packedGroup 6 0xd1b044d87a6c16360c9b04cd8271c3e4e1e471a849e0842e7d7461927896182a8c308010b048282417623488ac30c2c2c12e61ecb27d082dbcef4232f11356824ecdf430b1b1eea53e8615e21f04bbd0c271c3b8e0b1b064d8211c167673a0b5d0c3004bd420908b9d0c93c4be4153a18f048cb6467e20beb060d825cc2de60b0b0f459c6843dee79a18b04828243ee215b10b445c68610021e090b048282419e23decaf50c9db43c6216310528859446bc21e40a350c272412e17aa18600824244eda3a090f18858c45bde1748a150c346c11360b1b064d8271c3e4e3508aa50dbc84b14224f127908346ab14375011a7082c6c164e35090ee38326c16765f2197cf89d82de4308472790c2c6cee4309c7239055c8618022c99060e51c862b86285f0ee156c8618020c1d04e38771c16360c9b068d8211c2ff609350f1a8315414aa1e5d04ea87902f24315c312208770ad2435ec10649524868c4271218ee18271c3b8e3e61058d8326c683a0b2704939ad02ac431fe725109188668420d030b818d04c2b854a218ee18ab54138e3e610bea82c6c1a0e0af4b610c219469ba08830b128571c64921f38bc10c32b43bea322d0af65208610021e090fb08205c2fce3aef0b3357f06164e6b40b7e0c2bc414114fc1a2e083072ef830c1d068d87a6c5ede0b1b04cd8271c2c4e1e470ae187c4cb3821712bee0c30743e26171323a085fec19361dc722e0c570c3b8659c18f9e8e3d2d3830c0113b085b642fd216a10f2050706192652c12f60c211c148e0b1b064d8271c2c4e1f273d60c570c3b861f130b898574c7b8152c1860e9cd0416360b2734608249c1a4e0c9b0b4d8771c3ff62d60bc60c24d452c21e34b460c7c4c2e26292123a08b5642b8540c18fff827fc112e1f370b078247c3efe27f504df51d06183a093526a0878d2d6830c1d2aa08324ae6830c1d0efd8589c126a1e350f8985c4c9a8315dd055e87972aa831f130b8985e8c3b4620a0aca0c307419260ae30b718aa82a28308650fff96e0413fe08970f9b822dc2c1e091f04af859fc3efe1dff19f88cb643f9a0beb060d825cc2de60b0b0f4592c041a8a1fff14b8858243bea16b1059f87e8c10aa1f130b138789c16361f1b0f8385a1c7d3177819cda94c04163608471c548c8fab703758104f387b5c15de179f066f87f342b1e5d8184328e6d4168a217ebac0c7824112674810ba282b143fde089f0fe69f2044c7e339f0ae18770c48721ffd0b1382c6c108e0b271a8488e042bde08cf0ff08f3bc70d21638b140c30f42c7a1704be40c21941342217f05a287a3ae90368810b0f821fc5d7e16febc40c570c48be1dc2b440c20043c127701069882cc4196e33f105f5825cc16160c08bb80c97fc134259010acb87c3c17fe32d92580c20042b4235fea980c300412761dfb056c824d43c6a16a11f445d4061a361e9b058d8266c3c8e34e0ac80c324c3f9a7201048b878dc3f263dff0ae18770cd4026601058d92004189d6601868d8211c4e423729191f5a80610ca0b4506275c80610ca0c931b5f82b9c19ae08531eff95004168a098eaa00c263c2b861dc3240082c6c1a3637bea400c3004183a093b0efd85b1c2db20ad91b54878d413ba0cbd0b508b20413053dff84e38cb547e7d35ff8ed087a024bff0c010484821945afe1f310558859243c9209890adb87f341a8a22ff8649833b4673e15c30ee1890e42c4e1e27058d87c6c108e0b270b438761c6a122639052685f4c14d92d7f93df87a5c2e3e157f05ff87f3478fd217f99cf8570c48721627069382c6c2d3608470ffd8baa278ff086506a28ce7c2b86086506a288dc448721627058d8defe108e3c3e93dfc242467e232d905f58306c12e616f3040582c2c3d1634bf04a4835243b2e2ebf8fe68dafe4c7e26bf99cf8570c48721627058d8211c164e36409a5fc20043c12333f05b085d843ba120bf990687d4a7e7f09c70ee382c6c193608470bfd8c8fa667f3a3f131f87c3c10021e090432828242c120a450fb7823c42ee23d6d0f40498fe1a8a08649d1fc8f7c547f1f7105044c8fe63120c00911fc25b415993c3f8ae189c842c4e0927069382c6c1936169b0593820ec19f61ffb175489ca461e2364091efc78242d121f49166f85dfc3f9a20df0ae18a6644e421627069382c6c2d360d1b0ffd8baa449e20c4e966fc324c68be1fcd192f8214c6ebe20df8ee38326c124e28989bafc570c3b86299913908589c3c4e0d27058d87c6c2d360d1b0f6385cec3ff6265f04c78cecc5d3d265f860e821541a06336a992fcce7c2b86243919ea8589a68bf1f0f16cf4917e3e060b031a094a17e2e060d031a094817e49e23f9f856c8be7e2db20c01060e85fa43fd229f099cfcd08456d23e611a0e4b67e10021e090504858243d6208c90f40878843ba12e9f9d748260a6d3f0c1d059387c9c16360c9b04e38291c6f821dc29a4fc20043c121eeb0ef5825cc2de61e7306458222c2d121609050487ac46911231f8bb1856727a3f08930ec982fac12e616eb0f7587a8c3c25211f8fe68b2827c3f0a43043c4b87e12da1dec9b0fc584c3c261723160f4a87e2b3a166b0fb987fac583f0b630ec94d07e2e060c32920fc2074112616130f098228c2e46159d0535859ac12e61f730bd587fac75c21dec96f7c784418a21e4092f7c310c136539ef8b6d8858413b615db064d8266c148e0ca716774ebbe195a1fe10efa897d479df1df51a244b3be770235089a77c22ec177625549c77c78243bda096d0b448fdbe17c21dd097b7c346c3d360b1b04cd8271c3c8e3b810ee14f5be11461e131ab7c7bac3bd609730b79879cc191630ae9f37c34f42c252e6f840e8b6bc12e60b0b0f758da742b3a166b0f3587dcc2de633ae9c37c78241ae6177305b987dcc1196168b0b4487644154a0bb899d7c5a2c15e632f49ed7cf75c4a5d2daf840e879cc19160a6b197a856741116369d0b79877aa6d5f0bb119ec49abe2fea0c4305614aabe783a0c1c9957c84b43bd922af905787822795f1e09064587d2c2d12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57898432859cc2efa0b12bdc4ccbc42edd5b8985039a5c42c0d4b898f4d89a4413361e4721c4c307418fa7fb0aec4c300412120865060e8324c138e15c705e382c6c3e36169b068d82e6c2db608bb06838211c164e09bb057d879042e921dd91f0090a243f060c430f2e87d4c17d23314a144c300410ca0c932c4485f9415ca0b250fa99f1443eda2fe2ac44c242410ca0c1d059c82fa45be21e5d0aea87bd42b520aa90f54834541ab21ea0a384c3004121208650b2195424138e0b1b068d85b6c17761e410ba483544113228f4aa84c7b0c18fa3eeca284c2194c41215e50ff28f804a2e20b270b9387c9c194e1643058d87c6c1936099b1a0e87aec2f76089b0aed822e4f6e22df10b3c5882690125c7138388270c3b860b1b05238590c12fa1ebb064d8d04c157675e0a404c300410ca0c1d06498271c2b8e0b1b0f8d8346c2db608bb05dd827ec1a0e0847059382f6c13761efb0b0385a9cfae26f7126788590ccde208b90ef482fa45be21e410f2e899742cf20c7d0b7285e945ca61f530fda830cc75a61f8d0faa59bc612120865064982b941a4a0b250b3c85d243ea60899064c87db43baa1ef4a678c3004183a0c930eec9db44483217390fa9877a417d20c430fb6879043cba15d50f7a5bdc618027b710eec9db442e720d5114ca5edc618020909043282d442ea21e410ba4877a4b9a17d7186008219413ca17e50f9c822e43bb21de916f88590c67d96971858d87c6c2b8e5c70a8b8cf804bf6241718453877642d3616bab738c211c148e1e47058d8326c1336095b04ed87a6c90e14a718f938329c1936099b044d8576c90e15c71842382c9c7c027070ba38c271c2f8e0b1b04cd8346c2db60b5b2438c92b4d7417071860e8270c3b86173d3fd8c25f43cb95fb1843287f944f854fb184329dd44192557b18ed182812cf631da30fa951ec614661d92bdd8c20043c121f4906149bac4115a4a3104b9879cc19161e810b7885a22eb630d050bee996c612f6169b0ba35e6c619261edb0aed87c6c133615a70653826cc3ea57eb185568a9643bd96eb18fa485c4460ea5730ab58c2424192616db0593932c4e8a21748a558c5e14158e169b0bbd58ac619da0c6d064887ed2b96308013c588224a99630c9305938269c3ea60ae312f75e2c69e6270b10ec987ec4731d70b184008224caa621e6d04088e63c3b256f31994a85eaa9e631e092e188224aae6308010f04877b42f5609730f398322cfa621e810fc885a22866323410ef65f4c6fc621e08ae98c7f742b396d318bd1834129a63177505ba826caaa631e090449879b412da1d9305f58306c12e616f304c587a2c80217e31864582e2c3e521688a718c322c1516097305b985eac12361ded0b998992294631e09044985eac14361ded04e9970c63cda096d19f0530c65c3e1688ba18c242410ca0c1d064991c846d3e09c70ae38771c16361f1b064d8211c2d4e09270f2e85e8c16260ae30fa982494dca22863068a52f4610ca0c930fde85b8c8e4209c705e382c6c2d360b2704d382bec3ea61da530e883452d3a316db3b4882c6c3f7a7720b0e8c242410ca0ae50f129bb4613661f6d0ba45db461212086504e38571c16361f1b0b6d822ec137617490eec834943e717cd1849289772b9a30d25045c5b3463d7609bb058d87c6c108e15c73a4887e0c138568d1af2885d2291a31da305895c3463c121ded04b6879b42d1236690fd8820443d917751863987ecc3ea567518f04878a41a5217292248877b296a31e0b05858b752a6a30c1d06498340c2e0636d4aea8c310c15c626af177e826caaaa30c9304e38947416361da31c315a5463c120a6b0b35825cc3ee61dcb0b4588c82bca31f533728c5c0c3b46086d06195594668262aaeb328c300416aa0ac10fda5694612120c930676820a410660c6cb128c21942c4a5450be28c324c2fb60b270ed49d1463eda1f52aa28d01448e42749104e1859f4108e3413058d8768c14f61604a028c3074138e15c7058d87c6c108e167b1f07879728f230c1d064987974555e275505235ce463ef60afb058d85a6c108e0bc73a485b64614d6166b0f35825cc3ee616f3058585a2c15e63c6ca4c8c5a24e32308250b5687b22c32336410ae18211c65820b1b04ad9ae82ed2316db04ed82c6c193609c705239d242d5230c1d068d87a6c1636099b04e38791c3cba167d06818770ae9230c1d2390859f43cb944918f048224c15da16ad0556894e42d1150918f048224c3b261dad049985b2419c94f1185b985c2c141157118664876b2ce231f71111f51c464d42170abd88c5ab42b62168cb588c200410160b0b0fe8878841411431185b9835cafa231f1327e085c4ada231e730bb9825cc3ee617ab0ff587fb4a82217ecb488c2fac10d65110b888c7faca2231fed0bf6904463c1208930f36825b478a14e118f0482b242d921e38b308c2cd42de946118b218e4a2f4231e090f3985dcc12e61f73040585a2c10623b110fe8570463c12089319f88b332e8231f731d8a550463c12226104495104667e21fed19f88e9442fd948118f048224c3c5a092d0af6500463d921688bff0c202c5df235fcb7f0c5f84135a0cb4bbf0c346c11361e9b058d8326c133616270f938791cd68153e19eaa877eac7c31e9b144090a82fbc309910f4057786c502081cb6f0c5eace3c2086abaf0c7764483155e1b4908ce7c2b86238118a2890e2d3c3080b05059c78612e61f730f3987c2ca8c17ee18f2e8340c2f4617dca770ce7bcf542095b05ad82c6c13360847059385f1c6a1172e1a17094b8649e20a4eb170c220c4ccd42e1ae708293af9c30b910b4457386e1c248e1042382c6c127678210b6c824fc2dd234dd2bb052386df4234e0b870c271c3b8e0b1b064d8211c167616d91e2485ba4aec30c390be759d86d6c20bbf0f8782ffc4fe96b61843282074112653a104ce87f0c18461e970b5b85c7c2b7e21f52cb09f984168a094eacb0c78243ce6177304b987dcc1616168b3cd05f986129e5461058587c2c12e61f7306458282ce8c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f470b9d8e83c15b21f590aea91322a3730865060e8324c3e267cb9058987d6415c616e3069d87d4c3cba1f1b04928240c1a8e16a70bee8263444d17cb9860e87e8c3fd24cb993b482c4ae97308f7054f8779c3dde1fdf0eef8277c2bae1fa93e8c87b34b6d25338bf9cc599412ca17650fb28cfc465b20beb060d825cc2de60b0b259cc7a2ce341733986a087a02a6737239068d85c6c16361f1b0bcd824ec138e17bb22f4924e413424b012f4c8d38292730c011dc8977a4b8b27719043792e24fc3243190f6785cbc740257190f8c834843eb21ec104b05c8e6cf32655922f4877d4138e15c70ee385b7c16361f1b064d822ec17761fbb0fa3859ec1a8e16a7059d8261c124e4d59387487b3c2bb20d792b6c9af642e5e7cd92c505af662c8663d9043782114bbb163d9843287c64134a0878aeecc7824ee320b0b0b8587c2c12e60b730fb98322c17560a0b05e5821ac8a920ce50f928329414f216890b488fdbaadb30c9319f882fac12e61fa33d2482c2c16261f533b8c82b8c10dd7cd9860091d643eb21ec10f2087c84b1b2086f042292362b1b30c1d1d078ad8291b308a53b8c82c2c2e161f0b04b982dcc3ee60bab05e5821ac8a920ce4a3acc3004183a0c590b908790464ba16c136ac879742d3209f935245b5661a06351ca6acc2684b141755984378229465b16559a0ac91566960279598f3985dcc12e61f730bd585a2c3fd665e8a0acc219477225de93b8c821bcf0b21ecf06bc89734b8b251e90fe885cbc2d223e410f8c826945cda09c6ae2cc202c2c16097306798322c17d60c6b28885e16618020c1d11c08771c19360b3b1e24857a43eb217210b4c8c9743cba0b03178e59e66100209f53d0c9ea64bd324b011dc890c64bbd2172f2674824ec16760b1b064d82eec3b8e7e190f6795c642d221fd105e8835941412160906789dfa2bd331e730bb9825cc3ee617ab0b4587fac84317a9984d08ee44bbd243190b979dc6410de1f19244c93264fc321ecea64cc57a43eb2093b059d82c6c19360bbb0ee395c6291330801060085a441a421fd10f2083594128225ed16445dc66108a6fc0ab8cd2c642c860c1d0b61859e416063994a58cc2194192617a50b218e1528633097924f45f46642226fa915b48b28413ea16270f138349c16361f1b0b4d822ec17761fbb0b3d85cecbc317e199a249c7a2bc331dcd2e0c9e864be4209a124f4900642e5d7a1984058582c12e60cf3064582fac18d642198bfa970442dbd5c198fb2835941af209792ef487b3c2e5e2dd904d08282415e2086f0f8c980662bd21f58a00cc590c2d863d8d10268f5329fd33aa1049d5dfa62e821e80abf4c20743ffe0bbd050e85ef2b7d308311424877847d6973e98608820943d9163e98ec887ca287d30b0b1e8887c2abbd30b0b0f85825cc3ee60c8b3488597a667e25110a2f4c27d46d5979e98b21821e2b3d31df5239085b7a93d3422938f4c5fd42dbd51e98400820c43fa215e13ef057ba615c61584b774c30043d820ac1045c55ba61016160b04b9833cc17d617cb174c52ba65e220c1cb974c2eb42b46341eb174c242410ca0ae51fea573a62d1209ad045a533a618020c1d056c85b64193208991df8563a63e2617130b5e8d922e1d308830600824242fea69d12390975a4c41263e1044887c442e922e892ec456da6101a4048b5b4c202c2c160973067982fac18d633ccbeb4c220cbad317f53104822443e224708aab4ccfc411261fed199685fb2b2d30c01060e901a4163608471c548c1643c4e0d270f8d85a6c2d0e1ec70b9d85b644bc209dd0f208260c17821e551f90589a6180231211c548ada460b216c30f138349c95521f1b0b4d8595417460d470b9d85f744bc22bf0a034c589cfd5215a30f895bea6e25265a8a7d4c9afc13de53a9058d8211c787e0bc70b4d830ec15f630f0a9d4c7f6c3ef630f0a1d4c24d43caa4dc8aed4c242419261ec504e28594cf15165a9864995aa43f260a5306279daa4d9521dc30ae193aa42bbd7ea9860e824ec2d8e26d8a754dd8a4900176a992788577aad535aa93694893c413de26bead54c9afcc652098ea554c30744e421e5d0693832f42d36173b056c5b2a6138e1dc7058d8326c108e0c272a945e2a618020c1d04f7934a4787e15c304238311c16361f1b0efd8589c16f60a27049a878d42e261e55045e879042d420aa1271458ca653321fa32f908ac543e256d2984c789afa9a53339f1f9f827baaa530c1d059d8249c15b217131f7485af417c57129868d87a6c1636099b04e38589c3c8e26e8a714c261417c57629858d99802ac531e8b1e36598a610ca08f92af05e8a611aa1f1b0f7d5a8a64e527828a514c24f415a972298ff685fb43d5a21c8a114c77d472097c298f0485824141215b113285d0a63bea44291c82590a618d65c10a214ccaa43fd97829bbe4920a497926ba0a414c5b6c13b615db058d8326c133609c705238329c6d5977c9844d880344d2167c9844d8803451597bc98fff87ae4a39215b8a5e4c256c16b60b1b04cd8346c164e17c71f00986429b930c010f1a8faa43daa2800a2e4c30045a420908ace4c3004183a0a950b4a828d2a39316a505c15872611261e730bb9825cc3ee61dcb0ed585eac3dd61feb0f098584c164608a30ec9942443c661deca164c21943fca3e0115e182ce2999308650af28f8047daa0878a264c7b043c8178c984b9928c2b19309e90f1c5a32619265d490fa98571c2e061f1b3fa4c581c2b695f49844985cac3d560beb04668764c2e46160cbda4c2004103a0b0b04258352c2c121e390fa087d7413d15d49bc908324ada930afb39c885a6c3f7a0bc7239051526184a08250ed68cabad293081d0449828741ac61d931e8f82fac3fd60c1b04b987dcc2de60b0b0bb98d7d2f49308650b819f342d4930c1d06499248498921f533224879743fd217a30f025312610ca09250ed185812c8930ced067195e243f46082cb424c77aca09216f3044554126547e349eb024d0e24b1414049b7389d1c4871236ad05938c9b494e1) (ReplayFast.packedGroup 6 0x8013d32878228b2b6495334a87e14a829699586008307410aa0a350b6a87b547fe21e5d0f2087f041a06178d0bee59a5612120c93320a85b143d8a15c50ffa9c4543bde59050fe885a44a22a66150ef78e414125d6495840e8224c2f861fc30b8f878742e3a5625398a82ffc3fea6f14af8ac7f34df516f15a5c4893c4feca41c10b9f87f342b7e0cad3a149fb94135d731598a48f4444a91631584328777c153e094504f78577cc4297515989485bd2aa2b1dc3121285ed28a2b0d1b354882c6c3f0609c70ae15c456b8b251158fe8820c42d221ee1330a824bca3d20ccf04418f78acc2b1643053c884342b855a1584058582c12e60cf306358de72c42b7c150fef99052f82b08650b39823dc153e50c52a0acb1d4786964158400820748dca096906b482da41602089d047b900563c125ee50ffa92e24feca0af72c828a1243fa245e528928b7343ee617ab0b1587cac2b560973056a858341916322d0b44858a4199945e58f04832b43fda17ab04b98322c2d121d91043b9fb96ef4221b8af72ca834874a0af70bdb83034c7c26f64a372d6b94acc97ae5860695282b5cb5b650ffa92e2449e254e537b2977a4ee320c6f18409de844d5a36acaa72dfd94139e5c592152947a4fb8a1f2f0b36886e46a92351504e35fd96ef424720afb2c9ab4c0916f659a6e8271c3b8e0b1b064d8211c167633b2adb2c20043c1259051a248a124720a1fd10418877843d0208210f4885a24fb8a166d060087fd4971224f10f208d524108e0b1b049d8271c2db221b90ef485d3aaccb08010f0493194f4cb5905142487f4410621de10f4087a442d120c8b04b985eac5b994c65ae2c87f44106216910f7085b7c1002086529d285fd43d9e47212152947a42bc209c7064585cbc3d020b1b04b98590cd6223f6d04228269410dd53a5a65285b7ac74b5b890fda50e963c127fe11dd187f4417c27ce10f048224c19160a8b0f459f71412e60b730b7982ca41a9617ab0ff98232c18361fed2d528764c6cd216d3061c56a9611260d6d0599834cc465952a58be79a294155d42a58f04820c4a94a2b10b652c5fd48a114ca58bfa8220c8a1154a5840087f4410621e912c52c57843d0168a5bd08947a410160c0b04b982dcc795e0b4b1ad45bc9619f20bb6a792c219419261fa33e5c82c4c3eb20ae30f428ed02964b0a0d3d505cc96108a7b88a992c211465e2096ea192c33e4171d7d25936e82812ba4b080105048582417623d710f40835e43c42249cac92c7fb42fda0aad0b5693cc2a24b168b04359c442824b1fed0bf6835b4ff896e258bb98e404da2176258fae877e2ac4b094504325989610020c010432828242c1208f10b5887a042c4a15e904a0898b416360d1b0fdd8790413f208990602897cc3eb168258f8c95912904b1daf0f8c9ae12a04b17a30fac900962d321e5cbfe2c2db44c915fc5946983002df8b0c1d0ae3955443e361e5d0b3d9b4c2f78b0b0b0f85825cc3ee60beb04358cfc46f3943c5842285a3afb8b0c8b0f45825cc2de617ab060d8cfc42fd945c5864c8210c3eb22e951a775271612763589059d5471610ca16250af482ce2fd8b0c930fa982eb4d1914ec58b138249cad8b0b1b064d82c9c3b8e5d48ad62c789c5cd20d04a562c28f42b3972c58efa8b1d4689162c5a5748dab2858b09730fb98322c17d6086b2e085d31618060c25061c593163ce6177304b987dcc2f56168b0ff597042a18b0c45061f583166a2a093aa062c775415e97f458f75857ac3bd609730fb985bcc1916086b04459f51442a24344a5a2c35e43d9d7345843282e9412a2366ca1a2d75142fd97d458ff697516902217b304db8f832ea8b0b510ba891722ca8b166305318260af28b0c1d064987b8c3e7a1f533d2485c0c2d4e38250b6157916175a1703106a5391678ba0c00bb22c5c6417715645b7c285f34188a393506bc825e4119e1e2f3d4298064848b0c1d0649824ec16760b1b064d82eec108e1f470ee387974470208432b8c85b0c3e060a750fa987b8c13796f85859387c9c16360c9b049d8226c15b224f10f775ae16b6d253853f82905e2a70b7f050fd190414b40a69853d429061413bd7585858587c2c12e61f7305f5821acaad16985bf8287e8cb40a7a852b42906163f9a39b511b890704181a5969313455a16e90a0b1b04239d2e2f50b0865064982fa416061f59059d8326c3b8e16c30b218310c7eaa39dcba42c3004183a093b056c87d643d8209dd05ee82fa498f27b04b042c837448ba1e80bf82c2c9c3e4e0b1b064d824ec2c4e0a473e5c87d62f60b08010f04974141a620b310b2b82f5c10127d0599a88d122ba0b1fdf0ef38777c2dbe1ecf1dc897164689179059a24964161016160b04b9833cc19160beb3214504163d9a1f130b138349c1636169b042385cec15b239b53a5c56816183a6c05056c824ec2e760b1b0b4d8211c1a4e4cb8b602ce6d4c80a0b1b20bc987e2c80b0c01048482194183a0c93068d85b6c1af608470fa3892b43cba16e32bc48789c1a4e1f1b0b4d8296c17b616a70b9d87d643d821e410f9082c84137a2fed05c285e0c15ca09e50ad282fe43ea672e90ba4857a43f5a2da8b0fcc3004183a0c93049d85bec150e09c70b1382a9c3eb20b130f8987b042dc60ae30f66879743ea60c4705238591c3c8e1f1b064d85a6c133617bb05bd8276c15760c870f4d878343c820b210af49e9242bb2175528bc9e5e43c9a17d30ee18e0c477b27d792408858fc43b21dcebebcc575c3fbe1de7047b8777c2dbe172f3d0c8e412f2f30909043282fe42ce2286304c2545e610ca09a51686505e63c1208930fa282b143f460c93363c82c6c12761627055387d64162616e9057187d4c2bd27fb906bc8233ad8f308472bdc531e610ca0c93062d8281c2c4e0aa7058982b8c3ea60bad397485c94192220d4bfdcc57a4f49277b9046753ee63e4209bcbbdcc9c542bdd57b9860e98ee43cba0ba328dc8349c2d36173b29dcc7fa43eb163b98b71976e43f460b12aedcc30042c4e0d27058d85a6c1a36))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25cd165891b92cf5b74b90f6f51eb6103a089334248784c2c26176305b18567416461d9305f587fac183609730fb985bcc16161773259c566b63c12546104b682c2c2e16097305b98322c2b1616890ad89cfa2ed5b4fe91d0055ab64b9a7e74b356c25cc3ee617ab0b4587fac88214aad93d68907ae55b1e9913b054ab61002081d058a85c543e2a0895064a8279c3dae1f77057782e7c2f3e0c5f052f82d7c2ebe0901048e9ecb2fe5b17031b2a82b0ade5b1f530b8182b0aee5b082505f08d6a4b71a0ce4bd96c2194909a0cdf0b39944b42cca096519f88306c2de61e8b2a96827d47721552d8f0482a7c16fa4b8d043295fd42b3e2fe128a0544b618025acd054f9ab3416fa08d3351695fd42b3e1fcd292692934b85a1e9eb516c2344bd9a1e9f0600950b42b3e1fcd2e16c2154eeea20732226824d2a85b0aad39e682b3c184a1e090432954342d120c8b04b982c2c3b9617ab3b8c833943bda17af0f92859b499620b1b04e38bf848e4173cd8f0482194192608f91a6e8220c138e0b1b059387d4caa1a16890645825cc161617ab3b8c877b42f5e166d0ed297542bd9b1ead0efa87fb458ea43e90bd585824413a0a08ad66c7fd4153d6acd843282a7c16fa464d24a68567cda9a1e9f17f091c849d8a09c7058d82c9c3c12086504498324caa1a4f310b448322c15161e8b04b982dcc2de60b0b04d58306cee3208cd0ec985ebc12c60a330f22923443ea57d4d843282be499196d4d865687ffce58a1df518d087fb42c061fab05b9823aa929b0865048687f34ac9a1e9f396282b3c706208f91eff9e202ac9b17352a869be328c9b57f50acf92934849a1e9ea526c77d458ea2848a926c219415f26c8ca126c30043f9a0b7d042a9ddd46d52207329ba91136736a29d10f6085b048ee9484d843285ecce91a2fe135c65013611260beb160f8b43adf1b1e090b4493cc4191609730ed585eac44d95b8d855c87742d71b25d129c652e36aa1a1688b9c6c7df42b1d538d854f87fd4ef925e8d0efa87a7cb31a0a090585825cc3d56301134c65663615e2698d8bd7952342b1d718d8ef6823342b5a5090a0c6cf80482e242c8af46c782458ea43e9213a97f5410621609050487dcc119238910685821c4fb8a4f310fa687c8c14256c8dae0682a7a991b5e0d04325d236afea770caa46c93c4f119648d8efa964143fa1788d843285914feca3e01059387c9c16360c9b049d8291c2db2572113b05dc363c12550d0b448322c1516097305b9832ac2f5609ab36868bf244c920b6304665b436191a1ded0b9193cc2aa1b1f71151f825b470220b0aac86c21941926223904368c5daa21b0c29059382c6c3bb57e0d8afa90492bc1b420d0af287f94142a09151f008b5b43e4e0ca7064d8266c113615db139492c92841b63e129ba93b82b81b77c935145b036103a17190b1e8f9baa81b15b138c8590363c1215e105d8858241616170b0f85825cc16e61f7306458562c14161dd10ec892642afeb15b10b56858248e220a8cadfac782411261e7306b985dcc12e60b730fb98202c161617ab0f758232c2d161feb0b049f0a42b621ded0b4482ab43e1a0aa50ec88764c142632d90ee8858cc3fb21db8a37ac57846d5d7af59e77877d4b2096af58afa85e44ffc21fd0a97ac5e3c3bea4cf505278253cc98a4b00a67ac20043c121df53fba834c42cae7d050b045a3d62f1e0a4f04a78315c621a790506475fdd64b9a43e9223a5bdd619260a43105f5ddd610ca53e1040a9b9d28eeb086506a287e8cdf521f1305f296b12a6eb0865057c98f844e517d7585e6820dabaeb1f1b06a35b5d62ea26614a6bac3004192608553974830d440e620750fa985b5453a20c43155787b04dab17e759dc890fa4a8296e758efd8d45471517675b33a82192aceb514133b0599d62ef208f92d3a5e9d69faa1e08ad3ac207411260afd0b7e827f4a54962758b6a82bd284eb168b12885f1d6164e1f27058d8326c12760a472f90591d6110631d4a23ac3114a8297875858d8326c108e1dc71cb45c1d6183a0c933eda82f0c14461623041f97164e76a1dc7064d8249ca82a0c450fc282c4c2ffd73b590dc8d3742b5e51e905175f6d618020c1d3d5a87da411d20ce90587833dcf36b5c590fe8820c42d221ee12b5a87edca3d20c7710dc884344c1d4eb5849d95b14167556b5844185ce468ba34dcbd5ac3004183a40b5054a85a5410be1f5f365a50ad6186a7cb58efd95b142ff56cb5ae2c87f44106216910f708b72c110616cf2152947a4fb8a0b2f0b3691842816b090906499b8d4ceaa6d35059685cb43e5a09170abf990d4a82a0c452d0a87e142efe0abf228a87f34cb516d35b1f091c849d8a4bd504e38771c178e1e97058d8326c2d360847059382cec18760afb3e6a5b8d6986a472104e38571c16361f1b06bd82c9c2cf6523505f39b0d2a46b0c01048487cc411620cb13aaa5b0d6c62a0b8ea61ac245c3c6e63150627590d63fa208310b4887b84aa2a088305e7947a4195e16433a8a886e2bfab1eeb1e88857aa9fab080b0b05825cc19e60c8b063587fb47e3a17eca5eadd7549baa0b37127895054108a1f852fb2879ba9bab675522ca5d756129e0a4f239093b14138e0b1b042382c9cc3aa22772a0a587564c7e211f2e2c87f4410621f8f0400964942f561fab04b982dcc19160bf3215289d74622a2e5d17ce5f3561802090906768238415c215890fc4859a4a82a08450fc2831142ece1d9705339b0849e4a1e67060b97164854a6f312c9259d56180209090f98822c419621e4923908271c2b8e0b1b0f8d835ec164e167b3aaac2194192654150fc283114108a15b705ab9c55698921f530ed282b8c3b097e558400878241212685536ca879242fae59050fe8820c4720a28490b488778412ae1e810b21886e43d2209c70b4482c6cfb8a0c070683859b4cc2168558400830043c120909067085b843fce59050fe8820c4720a28490ef08359c3d02164310dc87a44138e1689058d9f7141a0e166d0b7a5b656ab2a1e3f22ca85e3aab2b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54bd0f408219c3b6e1ff52ec05630e5bb23a0130628c162e18708010f0482074efba1f7d252185c54112a16e704f382b5c11de0b9f062f82d7c19be2c950f4f831143bea42dd2c829190c79de0a0929568e744159e097916e6834bc2f561fab21c1825cc16e617af0645834ac2ee2168904d685f841169464384d087fd4b9ba4b8928be5290e3c120893325e9fa0c118a0cc50fb38339c2eae089f0af7877d42f9a0c453ac1826842b424b010f39835cc12e60b730ee587bac149609cb1fd4835e412f208cf0f1790e0c3b5e7183058c82bc4160943838432859143e3230813d42915f2eb07393504bc878bcc3061daf2cc1ddc6411c62c1327d05c60e3ec65de10b095860e10ca164534125fa0eed06171731be5ba0e3ee6177325805da0e10021e09044996c0c3c5a0d2d050b830dc15260b7f1486858fc792a4811062285eac3f56086b0635825cc16e61f730679879cc1a5608eb0f858582c96020a091e7795c0c3bc23488ab81c20743ffe0cb51c24822d2b60765030fc283594188a09b705ff8565c775208bf0ecb87734a97a4b012d725940e103a08933d0185f0c3f860a97065b878742e3a0bff0b9f8da543bea17cd04b98da743ce64b013fa25e80e10021e0904499d00c1a620b3105eb9bd7418121df53601c2c2c6f9a1f0aba01c20043c126b7d06b082d842ec215970bf38d0d43bea7ffcb001c284c16ba1612bffec3004121208650ffa920a4971224f1347e85f441af209790b338259cf1026d7d281e8590c138e15c7060a877942c8a0b1b0f8d82d9c180e0d0704238766c17b60af1047182cd4a5fa166d047a85bd4f9fa1ed51ff882f542ea21d8d0f208e5542e9152fd8bf685eac12e6249abe7ec3004121208f50b7a87b542ea21e410ba4829c416220c28b47edada4112548fd85e88202c1416160b04b987dcc19e61f0b0635828243fda17ed0f5687d342e9a747cb5bed65f43b9a461d0ff398df63fea5cdd25c4893c4a2f96d7dbc408271c3b8e0b1b064d8c3628afb3081212289d82b2fb1dcd323e5a5f6103a0a6b25629d1f2a2fb086504a29de84f1021dc324708211c2c8e26ad058d85a6c12760a7b0b6394c04fd520c7b34e099514124a09f9051a82e342c09747d8b95858345181647d840e8224c2b421da12580879cc1ae617730479825cc16e61f7306798212c1a9616cb05b587bac145609ab0ff582b2c1156160d2a5e87f9c117e512504fa87b442bea15d125c4986f43b260b630f368584c119a51bd851e82b52c37b081d0fff8234cd57a1f230fe28284c3c260c3d0471876f43df27624b55ec2194128a77a13c408570c3b8609cf1a0987ff4184a095d2c64552f63bea64c4b25ec2004103a08930fff85e9c172e1e770afb87fdc121e1e01068e822743e1e2295057b831143bea2fad216e9f8f45b9a51250bd587eac3ee6097305b9820ac2ed61e2b05f5834ac3f2a1dbd069a8784c2c260b630ec9984f63d5a0cd30f9a5f8f63c1208930fff8c0642f561fab0435825cc16e61f73064582fac12161fcb069585dac3f2a1dbd0f098584c16c61d930f9187ab419a628b5055a830242fc235eca81ed9f2449e23dff0ae18770c16061f0337ba5df7644ee1e8f0ac7876dc109e0a4f1bea8c43418ce0c570bc78253c169e64c52c8292c04f0da7d450bf69c8a4425179dd840e8224c16c617630ec982c8c2b3961dda3d6829ac2cd61e6b04b987dcc2de60b0b0b4582bccc6b97add860e82c9c3e4e0b1b064d829ec148e35dca16ec2c2c858a1f0aae6ec77ec6a2a2688a66ec7c2cc6b974dd8fff831143bfd64dd860e829f41afa1e5cac6ec224c3fda26e10bf65c3763cfa0cc30fa18230c10fa2aaeafaedf1d47c016f5d8be6826da9ebb17cd3fba5dd763ffe17deabaec7a443bc21e80a3aec8c34fee97b5db77487902b6bb090904328324c3b4a15a5346858d763b9a71a0a1aed6da410ca094520ae5b576103a08e33b8c82bc414260b0b0651825cc2b3a172b0f55828f42c1a3010a0aec33b4f4ba17650622830fc5962465d228e85b7a8cbb1df537d65e976fe724d1d0ade8b2c48712097d063e8211c188e0a470f2382c6c3e360c9b04cd8566c12760aa70bdd82dec2bf60b0704ed82aec3e4e1e9b3d8e85b7c2fea771d0afc98e747ade2e6f1ab78584c3c26172334a458e7619261edf3d2487d4caca23413044187b3c2bb2449d0b979c674f53a1e5928ce5c67614b2519da4b6821943b4a684923d68584c14d6096304b985e1416162b2ebd4ec30041212175924b682a643c821e7106aa87f042e2209b50ba49031413521dd5047a51276121208650bd28f87c14f23f590f2c829642ea21e7106aa87f042e221748bb8ec35e412f21ecf3eb485cbaf63b08930efa99314b20a2fad3c3685fb43fda72290b09878cc6fc14d1dbb0e830fccc3a0ced228ec5fd48e42492104e38771c16360c9b042382c9c130e67ad0486820b29c3b0be12a065d8762fc64a1d330ec5b7c8c3b1df53d0ed9314b20a6a1dbc368b732943b1e090b9a85fd48e424eb531f08271c2b8e1dc705e382c6c3e360c9b0b4d822ec17761fbb042387d1c164e167b0b038761c1a8e08270b538216c15f6426d0f67857641af24aed0f3985dcc12e61f73058585a2c3fd6160905049628483da1edf2dfa856c42e5e16890b2198f642ee2086ea0f6c224c1926090d3d2487d4c14660c430ec99af64e2da0c253aac85cba95db6d6d048683004183a58a123b687d642e424e45192e85b0481da1e5d068185f74cca25a5112dd83014b21a09f8a076c2194183a1d9d0b4c827e4180a1e0504928798a8edb0801060e87fa42fd21e5d11a887e0c10423d8d0f40990342e5d6d6d864987b7cb1427a490fa98310cd7b2172f38b6925b691b2086eb8b6c3074bcda1f592d3685a646f815e6d86008307418b21fe90bf48797446a2794527dc569b6183a1f59054c85a6464ba36130f2e509b6180253a50441975a4789208910560825841a425d88bc36c20043f56086b1964887d416e61f733ee28242c3e166084b7d6c3594188a) (ReplayFast.packedGroup 6 0x55f3a4f9825cc19160beb179790444a9c549f38f048202c13161dd1270e876449e624e310b4453bce12120a5b0b038761c2d4e6e510ba4832443b520d752c3154bce18020c1d36d18589c3c4e0d27058d87c6c2d3608470fa38351c3ff66f730f2e8340c2f460c550bee830d4692e36d6b7b9c30042daa3a0f24d9830d2cee77a112d0a947a2f6e71dcd38d98263c2d1e77b3347a85cd473de53e13ab987e3c3f9a26bebab9c307411260c930486924848e424ec52971820d43faa09c70ae382c6c3e3608bb05dd8211c164e0d470b5385764b6c65b5d0547996cc3ffa0d030b8187974ad624cb10fa985b8c3e92166d05199e1ce16260d233f588764c17d617eb04b982dcc9462178b132493ece3ee263e8bbd9c307483821fcd347a85cd4a7c242a3239094b8c138e0b1b042387d1c8b661e5d06818315478ee65b399fb8f6ba8b670c010b6a8e83c146a49b38ecc8ae22e3677eb32859546ce836675013f99506ce971224f0bf59c2424192616c50f6282714175e4ab31278859841a360b1b29d452ace183a750113568cbc4ef4234e1059d8770c16360c9b06bd820ec19f638d91878879742dba09dd3e92542ceef9224f13fb29bccafe6777a1135692382de6777a12470886e44d5a162f0637877d4e6455b3384328245c3c6e0c4f0b37833e4ec660bcd2e99d118c183a451512789de844d5a3968a299c242410ca0c932a1985cb4122e1e370627833e4168a763305e68ffd4ac657633af8a82afaac670c0110fa96584b24a796334f1878fc1282640d228a87904195e1ed505a88590c525221b8aa19c3004121208653d6987cc415620a490b248262414ae0cf905a295f4c106e7d751ffa99f4aafa71fcd117f59f4e43ea56ad396285f5c8e4209c72cb09a784d3c60b1b2a30990342bc208bb05dd82c2c3e1609570ee88576412e61f730b2185a44c7b20a7905e58983c16ae1f25068c82bc419ca0bc53b915eb4e10ca70133d898773483265753040a833e42ef20a8f2b569cb14d1ea78d33269c87d4c81a69e2bc69c3004183a1f8f246c87f3442226e75042a881cc6d52168f061a98f8c3c815753ad299594c10ca08d12b569cb142bea68f5215194f848e424ec504e38571cb6420b1b0f8d87c1c108e0b270b438351c2d4e54230b479dc643e161f7304359094c3f1e742327d45594e10ca0b4520e09df0449e15a538fe695ab4e58a15f524c9887d484a7080104498324cb2c269e134f1951841402640d0af082c2c2e161f0b0ee8825cc16e61f730bf98322c17160beb0ac582f2c10a270d133a8822b4155a0ce50ec987714146665930bc782a3c8e42164304e39e28c47f96593843282d14a9421f2f3be49fb92932708650fc7828fc168a54a0a0c9c30041212086504708338415c216e10533833e4168a67130fe68305cb2c221f52a3096494f2c60b0b0b8587f9c12e60b7306458562cf127086506499a78cc81a70d123908359c115a09c7330a95454163617a50b818e18ace2741c1396295882f627090904328324c3d8a15c505738263c19f20b45046894ea416360d1b05dd8211c49e271130f6682f34bb5217eeb889d5ab4e58a1def37099f7046e527c22b709c30043f9a17ef10fa9a78c1282640d0f208d554125d4a138fe69a70c2c4e1e27069382c6c3e36169b068d87c1c108e16870ffd87f34647e1fa3042a9778ae027166504b28cfc465b27fe385f58306c12e616f3058587a2cc6b967e38583833d28fc71fd1041882e442b2215e105f088602a7c765e31b5458f8e2daa0ac10f609b88abbc71e0d0600830d42c9a1ed51aea5978e1802085510398d7542c9969e3840087824b2c254610f4082c2c2e160cf104b982dcc19160b8b05f58562c9c3a168933a8825b43d227d30a971c219417ca17e505729be8ab9c7081d0fff820f4170574e3b6519928aa9c708930f368764cb9620beb04c8825cc10161dd0a871c242410ca08930649828a412da17490ef687894dca20aad3db1d1ec43ea55b63843283074134a16433cf48d3b413320a551a4b9fb82dac70d7b05bd82c6c3e3609c70b9397522f2c70cad2cd6877b2d2c7089306499b28c2f160b730bf58764c146651a32aa882b0c2e061f5328868242411260ced05149b28c2e92178b0f6d9e6c416e61f1b0bf587e1c3b260a3304765118ef5ea1e3ebc31d0cc47e1d58638649833b43b6a0bb50be9831b2c0c769c312b45018e3c6a09350f6a8ae22df47086524149b524e8620d150fc18249497a15ba3848485c6c11366ea30f8d8326c15c615a704ed9bb42db4717130f8982b8c2dc61da30bd18d04ca34559a38b56877b2d3470c5b05038561cc56151a3860e87974a6a2084710b082b0add470c93068d8226c16360c9b04e387c9cde595aa3843287ffc3c1e1673044754a8e5daa1f52b151cdb641ae542a3860698f82f947166504b2959d2d94716f10f945328e100270d13ef08e3bac9471e810af087742f1471da33f965628e10021e090f398322c3d02168904c882f843ba21ec913478302aee470ccb0f6585be416094723848487a2418521f510f5a82bd2e6475c5912e6947a2c64708472fe050c8e17ea0b3ebe91c5f142d115d23840a97372da4708010f0482fac3fd60c1b04b987dcc2de6080b0bb987a2c3fa22849041895d742d115e239f2c8324adc473c593d119508c3cba1e272eba9b562f4470c93042382c6c140e16272f22899642e25422391e89ea82f8470c1d049a878d418aa24a8ba11c77949ae954238432879142e2659410f895608e1802295504418daa410aa207336689ed72ff870bcd10fa90492df870d510f7a53f0e17d61feb060d825cc3ee616f3058585dccac514bc38ffa9bea2e78708010f048c8b42d120bed0f488a5642f554dc3915782a3aeb874ac32ce18358410ce1dcd3d0e5670e3b9a51c2b4e1c21943f460d450f895470e10021e09376182d842ec248fcb761c2194c98a5905356182d14736a418516ec8a262d5871db7350e52b0e10021e090449834c416621ff10ee69b00ad9870a250f645330e1002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1b064d859ec3d8e1dc70ee193ad4192609830fe98574c140947bb860082194183a79db054a85a543d2a15e704eb85bbc10be1e5f046f82e0418821f9d0ec7833e4168a663b0b30924ec3d9a1fcd2f5d9ebd4133d5ebba75d82c6cd1754ebb84848316c140e158704e38570c43725d49062185c9c3e361e5b058387e1ce9761e8906489618ae9770ced0476885a2c97709092fe285f2417921db4b45dc242410ca0c930b6d8341c164e09a72ea48571c178e1f1b0b4d8296c2c0e16a7057d994ec3ea60c43047a87db411661eb30ba4987441a2a22390ae4876d2ca770865049285c0cdca20c9116e5524ee19260c350efd85fec3ff67e3b858d8326c2d360b270ee38349cf581663bace4877ec17f617fb0ffd8201c16361f1b064d85a6c13360cdb0b1d835ec184e0b270fad859ec19f61dc7069387cec2b8627610b6c8324cd7b61f530f9985acc4b320b130bfc87fe43b0a213904f85af6e12120865064982e4c124a1da32bc487c4c3f9a0be30b4287a14989246a1068a5e76e10ca0c1d06499dd6c2bfa1dfd05fe87c5c2e6e164f0561833e4168a09c70ae38771c16361f1b064d8346c1a0e1607059d85fec49e227610b6c9436c1a7e6a5b299287b343f9a7f390f5f9658443ea7962a86dc30047f126a5b05ea829543c820ca1057a5dd6e10ca0c1d06499296c1446162304cb87adc1a9e0cf905a295e242c4e0927069382c6c1936169b068d8771c2e761ffb12789cc94d4b61ecd0fe69fce4ad5a1dbf10fa9a78c4372640d0ad75996e108e0b1b049d877ecd4b769c10f1a5296e180209090432830748a661f850bb2831943cca08452d9997a6c8e3608e10b70825242b120a670bb3833e487364721275a92484138e15c70fe682c6c3e3608470b038761cb0c60835062a900944ec1439b8ff39c66c16360847059388c443b8e0c9b049398c8c3d9a1df52a5e9a152e33716271e77877d4b20a1ecd303157a6e18020909043287cc411620cb105588592413120a5705ab833e4afa608373eba9426c2fae0cad324d886e4e8520956b24dc2194192609c70ae382c6c3e360d7b2b8d5426e10ca0c9323909b58c138e15c7058d87c6cae370b270b3d9c5528e37090904328224cf6e616150f7282f9419f20af90bbc8263c2d1e0a8f0ee69a3d494261f8f33b99faacebd6084706238291c3c8e0b1b0f8d8326c13361dfb04e38589c154e08c70ad38276c3e4e1e9b22d99006c3ffa174329a8828cc15c60b1304d98348c2cda1f6d3f58998ac2e921d93132487d24f1920beaa00dc242419260ac313578560c3ea608d30ed1830ccdca20b13045685d2412c60a292af98578417c22a812798833c4ae6175eb860083074ded616d50f6a879741a0617a3062a993ac15861e752575879041a360b1b062d8281c2b0e0aa7199782ed4dca20c90a575c30043c3217dd05a385d1c1936169b0f03825ec176a15c10682593ae180209c70ae38771c16361f1b064d8346c1a8e17fb0f208d25c2fb96f6b8600911acaad617430b819feac13020a55051a877ec17f60b1b0f8d8596c1a0e56b105ed831c42e224722aab5c300412120c1d064982b0c4d5e1f830f2e85e8c18aa0a350efd82fec16361f1b068d85b6c2fb60b27052d8581c3b0e0d470b5387d4c2fba6e510f0c83244b0c617490f20835d42eea3138a235c3074138e1dc7058d8326c1a361f470bfd916cc6e817fab860082424183a17430681879749b561e41068d85c6cb7460b1b0f8d87a243bf61e5b0583828d43ea241aaa6d5c30043b3275cb1d07822843e8e0cc7058d8326c3bf61707051a906ae2d6a0af4bf55d52ac1a36171b044d87a6c16361f1b064d8266c3bb60a7b0ac38271c2c4e0b7b0f938791cd6821fd534959652c53a154ab860082424192652f3041a87f54b856084706238291c16361f1b064d8776c14f609c70f2d82dec160e15a704ed87c9cd2561e410f6082b042d820d050ed185e8c12261f531a09826cc3eda26af239185d22d2570c01064985c84164275cb0bc282b8ca6a21f5305618234c2b0657f2b315c78241a121f710ec887ca4fa62178b04b982dcc2f5617eb2871570ae10020c010f0483074cd160b1b062d8776c14f60a070ac38251c138e16272ca58790410420d210b9082c84ad9675cb0f2e8340ccb960d090fb8876443e527d310bc5825cc16e6080b06b99928aeb9716e325588e83acb971e09060e82b0c2b061f830f2e85e8c16260963271885a243e920be131588234cabe556cb8f04820742cda0aed0f36825b4b96208d32ea582b0cd34615831a0987d2412ba17a30b448aa042fba0b13064582a2c2d160bb10af085ba412c6097305b987dcc3de6080b05858352c16d60d6b0b35833043ba208392bf485674793a0cb9059e5752e183a1743068187bd43cba17071d078326c198d594b86008307412821ec1056085b041a0a0d230ed185e8c12261e5d1a0987f7415861ffd3e2582bb412da7f8b04b98262c9c3a4a30be25c324c19da7bb13f58831b4fd167f8b04b985eacaf161ded068c89924741e0a3329518231aff171e09064585a242b6216ad2c5155e2e3c12081d040582c2c131617ab04b582dac9c3a1ded2bf485a2455020a8b0b458264419e20b730fb987744101208cb0b3585c343d72159d0bec82b72fd1708010fb887644d2c61f29315187a02cd170c01060e8224c1926165b0b6d85f6c2c760d7b068387d1c164e7b0b0ffe85d0c1a0617030f2e95ac499621f530b718e83c3e92166d0519876643c820ac10b6091c8c17b61f1b0f139e1caf6170c0104848324ca81615c70f8d8296c17b6167b0b038761c2d4e660b0f20820841a421721059085e1415c659410fa9830ccdca24ef3045685d243dea0a290b369e18acc170c0104a087b04158216c1106a83414df8a25bb2ea887d242cda6eb1067887dc45501540b86008307419260ac313578560c3f061f530f2e8f9b411a60c632bf9879043d8216c13ad855fce10020c01041082c842f0a09632af98578417c20cd10f4093cc455020d730fb88db643e51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf93d725e35e96021e730bb9825cc3ee617ab0b4587fac3fea57570f6687f342d7e65e8ababc219496ae4757866b8263c168a0cf932ab52d5e10ca5d57040a82d143f1e7b970bc75755e10ca41c1067c87e3cd70e178eb2abc2b9c3bde0c0d3fcb5655e103a0893242b82bf43dfa0b1d20abc78242b424b010ee6879cc1ae617730479825cc16e61f730679824ac2f560a2b0595826ac2d1608ab37f085a2470ea096d0fb882b542bda0ccd06568583290af4b010ee699312a0af1fed1b668d68280af209904325fe5e97ce77c133cb8349c2d361ffb352d59e5ef2f635153ee05ee5ea7c236a8adcbc2c6c3e3609c70b938dab2a72f0bcd326292c04cb2e0cad05e687fb4c98a59053c365965e3b660bb30b32825943eca56e92df45c65eabce4b011ffa9ff0a832f1dcd04329e25c864a083f0aeb827bc2bbe36990fef82e3c3bae086505a282f9c13be6c9704fa877d4f82d6c97854f8779c3dde08f70eef91562892f1feb380b5e25e10ca57170b738279c15ae1ed705cf85e7c18be0b5f0baf8563c19f247e6ab8bc219413de083f0eeb82f9c2bbe08f70eef87bbc13be1de70aeb87f7c171e0cf921ae5d45e12f24228aa8bc220c179d65178b6d8276c2bb60b1b064d8266c138e0a47065398b12822f081d060e87ff41a0620490f2e85a8cba616617860e824ecf0ea0b3aad0bc2c9c3e4e0b1b064d824ec11360a471fcf5f05eb3d216df04e382c6c108e4d58aa0bc24ec16760b1b064d8211c7a916817b95687972902f296938385c05e67e25124a80bd2e24daf96017997887d3a802f0b0b0f85825cc3ee60beb04358cfc4713967e78650833d28fcf0a9f04f7823dc3dde435ca5f3c24ec1676173b058d8326c2d3608470ee38349cfa2175e7ac7483072abcf17733a089b8928bcf0cad1424877843fda6f3139e15c79e99ce09f53b735879e3ffe369905a787df43bfd6ee78bf4822643c8176e78ffa87ffc3b9a790521915eb9ea5ce3f9f049d85cec1636657aa973c346c11360b1b064d8589c3e4e6b40a673c21943ffe6167044782b7c2efe1d9705a7877fc193e1eff0adb85ffc3efa0cf904a29959c8366750139b387b34b6cd7b678bb29f28ab6cf7f65045f8eea4f2097367b32d83074ea023f9f3bd087cec3b8615c304cd8201cf18165679f0082c9c3e4e0b1b064d824ec11360a4739d05859e10ca1fff1b4c969ec2bfe0c97045b8783c1a3e0d5f0b3f823fc3c9e0b453233878549f624267859387c9c16360c9b049d8226c148e205eb233c21943ffe4b870b0a87b9417ca0b790f578773480cf0c1d064987ffcfe727587059f98a9c49e239b50b2c825641a36171b044d87a6c137e7323058d87c6c1936099b32698251c2c4e08c70f938791c108a0d6f35a0820d43faa66a70bd18768c12261e5d0fa995a9e3c8609bcb353c307419260b13057185b8c3ea61e5d064185f72c54f0c0104848307419261fff202387f34137e73233269831943cca084506b792b1cd44e085937fd85a643cba0c550bd19849c2c4e1e27058d87c6c1a3616db05938269c2cf616070ec38351c3c820a05068285f74150a1685063885704190617492c3187d4c9a627c50b093d511c14f6167b04bd82c6c3e36169b068d82c9c17f61747377d828d2d44f4827066c824ec1a76173b0f9d82c6c3e36169b04cd8346c3e8e0b2706a38349c100e6efb297d5209e18020909060e8324c19da1fe90bf4879742daa16e327638589c3c4e0b1b0f8d8346c2db60d7b068385e1c3e8e0b2717f682f6c2d4e1e4125238e364137a1ef1045082fe43c861749047687d4c10da0c29067a826d418654ec785899291c16f6177b0f8d85a6c2e4e0ac72a4352b1e10020c0106498211c188e0a470f2382c6c3e360c9b04cd824ec14f61dfb05038561c2d8e162705bd8569c3e4e1e9b2923833642dd217e90f20820843daa0a3504ca9291c16260963057187d4c11a661470f4082ec42bc20cc12af9827cc2be60b730fb98302c2e961dd10b5c820e2c28f1e090f39835cc2ee6097305b987dcc1316178b0b45938749e624fb30b445291e122617f90ac25491e1802085937fd8790414aa0a352a2385e8c888d5447858985a141409444786498768c12261f530f418ccbc3cea167504d95011e1802478704238791c1636099b0efd87a6c80c54787b9a09f08c1636557ab5c3db9d444114b878fff9961c167e1dcd3ac38599412ca176528a090302eb0f3cef0efa97162cb0f1fff0b9a9d9ecfaf61ecd0fe6826fcfe724907041a893c43faa0d1b0b8d8226c3d360b1b0f8d8326c1336093b04a38589c118e1f270f239e21c3eb216e92d03835bca90f0c1d064987fa4b9f57887860e8324c3ffe0d19062c97c1c108a0d6f0b4c91beabe0f08010fff96584d3c221f52b5695184d3c60b0b0500990342bc209730f57877442fe60c8b05c582fac3e32085106b787dc4cea25a070f749dc8a920f0c1d0fff96fec1636093b0b6c82b642dd27ffb0f4d8266c3c8e5a071acc835bab40f1fff3b8c821141616170b3de2887d412e60b7334f18322c2c96158b05a5823acc81a15e1237a9c34413b20a3905ca82ab414057ffb86008d3c4dff71fff054c822641ade1eaf04229934ccee55bfb860e87ffc1a360b9b066d8211c3e8e0b271fcf834ec2e761f3b0f8d85a6c13360d4706938201c81f6084506b79bbec146a52fb062a90092ddf70c1d064985b5417aa3ff1237dc79742f460b130bee82b8c19061f52a97dc307419260a35062a973ee3cba16e304de82c4c3c8667b0b27dc2194183a63d90f8c826941286366d0f2e87dd44e8140fb8600821943ffe21f52b569a78c1282640d0f2087abc3daa089905a89cd146cda1ea104d2857c2faf74e7b3cbd82c6c108e7c232abdc7feccaf7169b069398c8af2f70c01049d877ece68216d9056c824d43c6a1e470be085a844e214e7bbbf0893c2ecf715f523f187734ffc1467b8b6c8d66415b15a7b860082194183a167323dd87da411d20ae905bb85fdc141e170f05ce82edc19f20b450fac834ec1676) (ReplayFast.packedGroup 6 0xd4b0bd5857b42cda501717848233c108e1fe10b1c82c6c3ffa22bcba0fc2004103a426f0b40825a41ad20b69043387e5c12ee1ff70487878041602089d3ab78268410ca1db705a2833e43b9a696f0efa9641485ba65ef3cf7835e412f217b7043b9d7be74021ff52a0b597be3dee1fcd26615e7be195a1ff53a809adbca24a59250fb985eac3f56162b0ad5825cc16e60c8b0fa58562c169668ef327785edcc7ae541704238e8041636087704e385e442b7215830ae1593be3c121fe129eb9f3842fa168ef8f0482b54a02e17b7282b87f84a7ae74c50be8820e42d12212d0b1487994199a0b0d06045adbe176633f105f5825cc131617ab0af693cc4a02e53d70bdb5d5be10ca1db705a2833e43b9a496f34b7deb9415ed496f8f04877d485ba3b913b8c900545b9a0a7706b2825e42f562a3f0b04821dc12e61f19064585a242b626b850f7b509beceee686ebe37c77d4da46648d2c828cfc4da9d546f860087b5417aa1e410f8887ed2d0df1dcd04689d73cef5e09e70f6b82bbc2b3e158f1cda944daef5f0c01048482194b65e1e790fb2835941af20979305797abc148208e1067082b8412921e97060b8299c3cce0d67182a87f34168a2b6933148d37413ea75c30ff357abe3fea50af23578335c2fde263f2f8a51abe180209090432950bc10ca64af149c87e3ccf921fcd369487794b046310d2ce185e3ac95f086505a29594c3f9a15cf045799f24969d50af8b8f98f3ac15f08650b8b82cdc2c3e16bf0be782abc149e1fcd05a28e6d4b1855b2fba9785c5c166e16bf0fe687fd44c7e6fa93b3a877d49426093eba97c242410ca5e2f04a487a5c182e0a670fe682d1419f21ff52af09339c3ccd5e2f8432948bc19ae171f0bf7898fc131e7f390fe6833e4d59e09f537d4548be3fea0c01048482194c79e440f3db3920bca85f1f31055882624106e0a5705a295f4a905f086523e787e3c3f9a6d290fc287794ad5a310d31f09608c8a660c8ea3e7c2194168a5653356787f343bea54a1051f58f3e10ca16b70adf8253c3f9a0cf92b295d73e10ca081d044991bdc899e1e9d0fe18308c2d261e970b5b87fd4e59e094f067c9ed9c10ca094f05a29ab3c3bea54a10b9f5ab3e87d225cd22ca5cb3e10ca1e790532835941af2596106178253ca8c267c905a29d182899f081d04499993c153a0afd04fe85c5c166e4d4f0ffa82194149e0b45067c94d3c1af209790be782abc4d224b4faa0b893c47401534faa50824fc3bea7a750fe89b53e8bce0830a6a7c25942eca1f6510fa96584d3c25461058585c2c12e60b73064582d2c3fea0a4f043282d1419f24b8939705993e1002081d0ffa93e3c2e2a0895064a8279c3dae091d262785d943eca52aca627d113c10ca158f05a29cada889f08930fff877d4195a758716e69449463421fab0fb982dcc2d563360a7c7dfce4f91e1f8506b2831943cca084522079d63cbb1e0c6f0bc785f5c3fce51b2aec7c77d4a97a7bc53f2a5d63e180209090b9a9ccdcc7c25e9b20c78238415c26e0f36109c79a831f528f21e293a3c17b2471aa747c323c69ba088304e39c4844cce0b1b05ea820d4108e446aa947dbd9449e26167300b5f23e180209090432887d4b2c259253f06951843bea0b0b0b85825cc16e60c8b05c5829ac17d6158b0b0d907dc881e6a0f0f98832c42fae0a57239082d14138e15c7058d87c6c108e0b270b3d8782411260c93262487d4c14661d930556983dc12da1689270e9045c3cae36fd31285b83e1802090904328238415c21fe70f33823e4d8416a0f860082424881e680f04708338415c216e1053387f9cf1261e670af495ad2881f0865047c9859c80ad680f84329945ca3ee178f23908271c2b8e0b1b0f8d822ec1a0e08470593826ec2d4e0d450f048242410ca50e3249085a243e9216ad270e85d24c1ee0c8f0b36858941106266718098ae1c17aa6fc2a8fbc2194168a5ef6a0fbc27442da25f36af7bd5284ef9224f1280b9094c139d66f7867c946ca8def0ae7066b82bbc2c3e171f3f9c898fc3fea098f0432833e4a7524577058d887d41a3659251278877d43bde49d737b2835e4a86560f7bf9c877b42f56086b04b987dcc3ce60c8b266e59dde13427d3704fa9e5dc15ce0cd705778587c3b9a098f043282d1419f27f970fe69badc2fdd65778b7c822128aef08453f595e5de180209090432981dc8b6e1f31055887b5c166e16b704c48773415a21ed125808295c3ce60d730bb982d1419f2097305b987dccafa6098b0bd585e2c2d161feb2f9b820da88ef15b106045e1de10020a2105f882d343d020b410546581de13ce17170f4b8773410ca0ad10f6892c0414ce1e7306b985dcc168a0cf904b982dcc3ee641c104c585eac2f16168b0ff587f34be6e0c16a2dbc2194836e1df525ab87f343f1e0a3f05a290b5a836f086504e683514ed6d6eb7856887b44856d76b78432877d415a21ed1395b90adc127e42d705275cade10ca1e9f216b8563a856f081d044992c043ce60d730bb9825cc16e61f7304c585eac2f16168b0ff597cdc2f861fc30411960dabe6f1e0904498cfc4966e1ded04b6879b42d121d930ad89b30a966f63370f045ccde1276351524e258cde2d5a35ed22485f4de1002081d3e1b85c54112a09e70f6b82bbc18be0b5f0ee69b8dc2b3e51378fe6821943fea43a92e919b9d2dc6f08650ffa8563c168a0cf93a809fd94a02e1e9f0567832b46b42249510da8cfc2f86f081d04499db5c2f861fc3041187a5c2d6e1dcd2c1bc782410ca4b0104a7879cc1ae6177305a2833e412e60b730fb9832ac1356168b338885a24f62215bf0fe692f0aa7af0c112a0658f5ea82e33b2a1ebc20042bda26490fb887ca418120c21399c5975e11aa0a34a2ebd52f4960179d78bd59675e12e61e7325805275e10ca0ae7066b8263c3bde0ccf05a283034ea026f64bb6bd655cf1ae6ad72d6b82734c5ad5ad7a3ab82192d5af1ecd316b8587ca5af55e7258058b5ef9ae4b00a16bc33e4a9417cd784329579c2e2e0b370527824fc168a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17630ec9856743d5a08030bae87cd38c831e09040e8224c3ffe79dd0b0982d743b7a697d051e8334c119a6fe110a064906cf9216d92fae9505b84830beb060d825cc2de617ab0f45891845b99ac419ecc8307398830cad255663106c9ba3f9efa20d083473de3b8104238791c1636099b04ad87a6c8445b841f48087bfbb083e9010ecb66107eb02b480f420fa4042ffda841840e8224c14d60beb3a3e856743b261e3d0b52879b45e5d8041840e8224c2ec62a1eefc0c782411a60aad1836877b43ffa096d102485a23af031fff4dc085f7bcf032049261869e063ffecb81044b61e0611261eeb1be6857abb7033dcd0ff666e07d2020c3ef5c0c332c3d966576e5c0fa4042b2d8b81ac6e8584be70317e356c0bf6051b020c01060e87da411d2ed80fec0c324c12760b3b3f1d85cebdb031f5905db6b6063fea0cf746c0c21a5d201f5818fffba404112e1f370b078257c1abe1dcd54c07e60610ca1f7974c07660610ca0b7926747a60658920ad8d4c0e6a05830209f568c0879e54a01d1818fff898fceebac2810f2770606eebabe811b4cb7a037d031e795c4077a0610ca1fff1dc88793c168a39b53d7387ffc108e0a47058d8326c2c4e1f272f11835bcbbd27718cd40c21943ffe09a17e4085f7c960254bd0f2782cfc168a0bf56140c23f446e27780fe40c2194102a4b010fff952f42fbe61e7059f82fd4d70db4818fff826fc179a8f010f3ca2204abce4b015c40c21943ffe1e4f0fbc820bce3ce775cc440c27d54a02b081a58082b443da21e7306b985dcc12e60b730fb98262c2f56178b0b4587facbe6d8f018432835143ffead010f278da64eebae30104fa9e5ec16360847458087ffc3bea7c23059f62c063ff608070b4d8266c1a4e9500f180def14abce4b013d738211c1636797b2a3083595aa01ad019b4c87ffc3c9e1fff273d85f7baa031fff7280654063e76447ef280df1bc8645a501843287ffc3c9e1f7904179339c2fbd9901b6618764bd2030c010432830742ce66fff058a82a542d2a1e950f738579c2dae09d70bbb833bc2dde1f9f042f8597c3cbe1f5f046f82e0418821f9d4600be8050c030cf90ec77e807b4021ff50b4f7680610ca1d8f0bbe82d15e402493b0b4f7c8063d9a79590b4f87f343b3e7bc57c0092c047722546106b29f1bce0ea099ed600c79cccd5a1772c600c27d410ca169f05be8763c168a0cf9249d87f357001f8018b30998eb70031df504cf9f2d4b39209a1580085b3c1af25ffed800d58fc110615c70f8d8581c3b0e15b52d288f69abfff4ce70b675bffe10ca0c1d0649969fc10ba0cfd0afe877f417fa17fd06a982c5c3e2e0d370b9b8203c143e0a5f0fdf82bfc2f3a1793062983514e3fe177d0b275c7feeefe1ecd0600833b489fe09f50efa82b0c17be0d3f04e38571c3f9a0b1b0f8d8346c1a0e17870b038761c665e0bd5052a82bd411ea1e4106a8823b289ff0bdf043287f343d7e5d5f2af392c04a8c2164f06b2833e4748671e70fe75ddfe10ca477f067c8593a8eff16c304e38771c16360c9b068d82eec184e0b3b0bfd8249c2e26657f05ef893c42c9d657f85ef9c5fc13ea1df50f1a894541a7d717faf3f834fc181a1e3534e08593abcff1dcd2a5e964149602751705f185abcc7b2164ead3fd065c16fa62bf0b168585c122e0a370f1b877dc3fde179f043f855fc3afe587ea23fc5b64ebce0ad8ac3fc98fce0fe1ff5303f5c1fe10ca0cf90627581feec660bcd27df92c04dd6e55e6a7dfdfce49b7e0c4f12788bdbca77e21f52c92877d48a2a1e3ea9dfc3594108a7c6f0b37878fcba665516a6dfc313cea0251bf06b282114f8de166f0f1f974ccdeca0bcea8dfc87d4b2c254612c9282c2c2e161df504b982dcc3c7e0c8b05c582fac2b166f6520fb9e76c179d62bf860e8324cc7be0bc305118588c2d2e0997055b87adc1a1e0b1f0baf825fc19fe1dcd0ffa9e8fc10ca1df50f9f8351410ca0b130b138249c1a4e0b1b064d85a6c1a361dc70b9d87fecac7e0a2f06bc8353cf3b60cf9127882b648c7e4b010ae1886e41a321fcd0f398560c2b5e1dbf04b98e1bc13164e1cab1fc219411f234dca31fdd0fc10c97a3f8432990fc1a261627069382c6c2d360d1b0b9d87fec1a9e0b453a1fc33e449e26a5ab21fc21943f9a1dbf2eaf9579c1a9e0b45067c82c4c2c4e0d27258082c6c2d365461068d85cec49e27324bdefc3034a7c55bdf8600893c42db20ad9044c8a652c7bf08010f049b57c15020931069882cc42e6217090f8482e9c3eae0937065b858041a021dcd044987fd44c7e70df0efa82f5cb6be0b0b0b85857d412e60b73061587aac17d61fcb05559e37c3cda0aed0ec99ed7c2d1a0a8d0b5185e52f1bf081d0566928a4199948df8efa82f5ae1bf086527af9757c18120845062b99bdc1aad4f5f843287f5c3f9a6fa9067c8315af6bf4a130feb56d7e10ca0c0904048211413420c5706ab833e4bec95d5fa00b8224adabf08010f0482194a0be0d6105b085d8411120c890ed38239c1a2e0a970ee68319c168a0cf90ffa9594c3f9a525f04d0893c4854667c917b787ff49041525fba809e17cb8be1df5222f5717e2fa2080b04b982fac67e268fd222fdfd942fcd785f86bc825e42cce09672a0b8e802a0bf6a9f0f0b858dc2bee081f05cf821943b9a759f04d08213c168a0cf929cf827d4f3ae4810a9cfdd404fb3e7f650b1f5f67e96021df50f3988d049021759f84329867c13ea290d06a282194e33e499f867c8213ae33f63e13fb28213ac33f08652408821ac3ee61f0b3b8c829bc3c8a084f0432833e43fea51b2b54fc78241126741f0ba287d14158a0ce7046b879dc11de1dcd043287a3c168a0cf9244f9eb942bdd489f8efa9d47c3eca0d6506bc825e4119e1e2f268f9ec7c3fda0cad0ffa992baf63f17ab04359b78412e61f7305f7879cc3e1639b521c19989490494d1f84d09d7baea3f1ff52b2987f3417de0cad270f9047c79de08cf33e4893c4a02d411f8b059a78419e617651f6c5387e13424b013a80879cc12e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce110f2e87af4146a1e35042a830b35c2355170ada73846183a0d0305ee856d36c231f83047a7584618020c1d0ada876d411060d0305a1832443cba16f504c0877048b8a1f50c508c30047f3e17e934e08311c3c821f1b065099f8b04230c01060e877ec100e0b1b04cd8346c108e1f3b340b879036823ba210f1f750461002081d65f085c543e2a0895064a8317c16be091d0f8eb4c842fc617b3054f87df4592a08651c18bbf842c8a17af7ff0d125c15e21f730ad58c043dfc31fff0622a05843d3e2fad16e685eac3f56086b04b982dcc3ee60d2b0bb5876f43c26404d309e8224b97c31dcd45f0f29859bc215b30bd98599412ca17650fb2aeb052642d781196c87df43fea4b012b3a7378610caf6e15d60a4c85d202d7810fbea2784181abd611278ba9842c8a1f6f2892977a4dd067718c4f0c22fcc98a42dd16e685eac12e60c8b6770b470303c30b270f9382c6c1936093b044d8291db301cee18fc2835957341f6e18400820742fc6c2e106b485da43fee1e01068e8227411ee34316630830357ac224f10622944943ee615cb78909e23414edc2e1840e8224d6ec20afd0f7e85874163a1ddf783087df4127e0c0d7eb0a3d8329c348297530952342daa1ed5060a828542dca1e4123908271c2b8e0b1b0f8d8336c2fb608470ecd8581c1a8e3ff10f2e9a6541a0617110bee85d242b1a2096c7b0c2195eec3094575306dd872ec217355d1065d878ac2d36172b087e1536c18761867691c843b8e36d32d9066d87e6c2a960f5b0de1b42fda1fed04b6884a3e6c36e253de2bf983a6c3086504d0a0d84142a956121ae60d86188add60feb0c93c57ac3300d2151775872ac2475d12f68b1d4f0da4b450bf687fb45f9229a2cab0cd14449e1e561d730b65858ac31f7d21c4ad184401a0a46ecb0e058568c25a171f006a586b8b251252ef487dcc2ee64b013c368a8fc2fda21290ff660586181aea60ff30d2c0465ea21f53ee28bf243fd9ae618b6f87df4188a5a171f00b1984121a1ff53a80a19838cc36503051f61987a5825f5d3bd09a704c18a48e0f530ddf24beba7f64e530c20741126099d0be187f0c3c3a171d7d6085f8c2f66314904b9879cc188a4b013fa28da7398c30af717d690b759a41b4618fef823dc86bae461fc3092c0348c308650f8c8e9b308c38b810f097e1863ce6177304b987dcc2f56168b388872186fa9a70dd7a207c18610ca173547d087e14102a0a150efa821a5bf421ddedfd0d73748751dfa1852787df42f9aa3a13f4185afb1f4308690ae682194149e0cf906228777c3efa1df551d085afdc742cba175d0c93c4601a7e82e5d0dfa0c12f20d791f0082abced5a17cef1d0d055cfee9a3a1840087ffc195a31a10ff6876542f56086b10fa825cc3ee61e730f8585dac2bd61e810ede8784c1442088d06046e6863ffe0c450422a3b0526428b2168d082fdd0d820a7ee8d0c7ffdd5421dff064f8223c3ede227704db82ffc2b2e0cdf0f7f82b7c2b6e177f0bffaab0477520c3f30f387734c98aa94104d0893c4601a6694f550c7ffd914209ff0aff8225c3e6e08b70f078347c12be0d5f0b3f823fc1ade1e4f0ee6acd043ffe36990befaa284137e1fcd4c2093ec4164e1f27058d8326c1276089b0523893c5e681a8a1a2eb9f1bb91430c010432830741926e9010fb4823a415d20b770bfb8283c2e1e167705db833e42efa1f59049d834ec16361f1b06bd82c9c2cf6bb210fa987694bdd1bb21843282494af619b21f4808327bd64317e33a6e6ac87d20209b6e590c77d59c418b218fffbbb03e6432fad216ea0c83a643e901066f64c863ffe1e690b07ba4043e1d83218400820742d0217a70f0083474113acd218fff8b735848244970bd587eac3ee6097305b9820ac2ed61e2b0695a2484188a1dbd6490cd87c112589218622b4483e2430af1047182213a24308930fff876f43f2a1e130b0982d8c3b261ead066987cd4fc7a0d34e710ed8843f4e179766106d8863ffeba21044b87cdcc98a42dd16e69d3751381ba21f51083584174ecc20f510c219573820cf961e0b48842d2ecc20e910f88843b4ecc20f110f0884162ecc20e110ff0843dcecc20fe10f70842c2ecc20ee10fb08411cecc20f610e50843bcecc21b26290b745b9a17ab0622bc70328431f7d43c0890b4d1fa0c454fe08b735848244970bd587eac3ee6097305b987cac2b56176b0645878ac1a56b2c10b06821d41a6ade40cfe0c20043c12086505b085d843ec2abc1040ba9f04142a7e82d3e0c7fd4ef9217d106bc825e42cce0967536096f7b5783081d065687fb43f560b730695823ac116a159548e070f0610021e09069882cc42e620d0106228224c18120b0b0f859d61412e61f73061587aac17d6086b6dc09e37b73830c6706228315cc98a42dd16e6a27062f56f1c184b98322da38345d731ae647062b3a081d0be8835941af2cc412b81830f53d83172305097bb061aee091f74808227b1d830c010fff85905b0820c96cb60d9f25f302a6c1849d8a454a82d86c1f48082dfbf583e90105ff6eb07d20216feed60c5fdc2cfeeac1f48085dfb558308657480833e4169df2c18af4a490365831df529cb74b06183a94c12fae9de84146a48e10ee18211c3dba0b1b7460ab30612762ee0e660c30041a361f470f2087a64137994c18efd8201c1636099b068d8211c3e768c40ec60ce6b4112598c184a29a703d183a0c1058d8211c164e3e011b5689a242b8e7a29051a683062df61dfb32eb603063c8e3b80ffa0c30742db20ad90ff48e653de8316550b3187fa42fba2e9d0b6c6dd06180208470f2382c6c1336093b0f4d82b64ddce16d8eda0c300415b216d979a082a642fd22800f9a0d19ec1839b34184008782410ca1fff0fbc82de43bea54bd041787abcb20a2dcd3ac387f842f561fab132a85f4412e60b730f4085e443b220c8b0f15834ac16820d352e746a5064d5aac41049d82cec16360c9b068d82c9c3b8e5f5d1188605062c2679dd0f096f906c006081cef20c20741126c64105098784c16c6) (ReplayFast.packedGroup 6 0xe7710f098584c11461723402079dc6103a1fff4cb8af5c43b7a1763051e820f41426172371b8879b412da4f311b3482f84a9c5e3718ef685eac12e65f490b528bcbb7ae3081d0449af9041146175d06ae82d8c191a0d4d0ef685eac3f56097305b982fac2c361d9306128274b32e30801044982bb4155aee715f2082d8c3b26264905f585fac154a1d9104b982dcc1016178b3a717b9c6103a1fff0edea0104147a0a130686823332ce308010f048282c2d161d8b0fc5821ac3fd64ca3057685ab42d1267510ec89d38b64e3aac16938c5f8c1a9ea270f138c311536c1a2718622af1c384e30865067c87df5e0e1bc71f638879e538e3e46127ae7b1c7e0e215bd224b9ba0cc3b9f471860083075d562f0710f3487da411d20b770fbb82fdc2fee887105db85fd5ba6208d8c438f38842dedf0718600830756f620b15054a85a542eee16ef0fcf8217ddf62ce2104cf7bec62fea169f051a877edda6217fadbd8f1ec4174e086704f38785d36c1c7b1e9d8824c43f2e1ed70b1ba6d8337630847052382c6c193609c70f938f8048e41d3b1e1d887d5c103ee25104c770ec7bb62162d051bbd244189dddb1c6d88277d9b62dab10ac7736c74d620b8ec6d8c21950362dab15358830dc2bee48110bd5831ac128a09730679879cc2c16b1b0d4d8c56742ec61613051e82333636381610b1f92c0468921dcf0ffabcb030363158f04278315d2d621f8f0edbbcd835d6317357990b38831d630893050987a3416c63340cb58c24343b6ea960d358c2005a8220c815258aeac79c420bd6ed58c2b5c173ef490f558c20043c1208650b80822041ac20c890ed387e9c11ce1ee70b0ba88c418cedcb184a2b32c5c4a28cb10ef3732c63dde8cb18fbea0583e96309a16a986d2c63e4e81e1064d8291c8711a4b18400878243ffe0931069882cc42e6217090f8487d5c146e0937069b87cdc156ebb3104d0821942bae0c45060487df4181abd6105858a55412e61eab75309e234142a0d5743b082154146a0cd518086ecc610ca0c450ff882c2c3e16088b04b987dcc2de60beb0435877ad08c215bd0aeb83035fac2f760ee98c24ec522a4eb4f698c2c6c19360b270ee38f8042fea5d48ea98c219411261fff449882f0c3d260993054b87a5c2d6e0aff04ff833e5c4a189318fffbb0c42b7a0b590be6b70c43ffece310aff8325c116e08ff3bae893c4600264dce718c7df417ce08010f04ac8c416c2176106448345c17a2080b05058582c12e61f73067982fac2bd60c6b6a686c8c63bae083f04efa4945c4a1a2318400878243e020c896ee86f0c63ffedc31848f87df43dddec31843287ffd5da281d17fe8b10c411ae091f058f833e55fa1c431f41887e5c3dae1637059babe442fade8318ae68e0c56062cfd1067fa40c360630865067ca274320631fff0687825fc2bfeba210f9f7ff462e8a097705778207c2c3eef90d7e8c57359fa31fff49e887d9c3cee08ef0ff78307c143e091f0af787bbd9dc224f1044d8326c3e4e3e0169e8832b4dbc21fece9e8d290c17dd93d184008782470629dd10f80832241a2eddd1e71085f9b3ba3e1d112788346c11361e9b058d8326c133609c70f938791d13a2e9d1067e8203c3f7eba21069f7a747c4a2162d148088c4313a31fff0b07829fc3efeb621059f7874613be0bdf7a489dd7303a3086706738279c3c2e171757c887f9b5da38ed10ae6a0b431da3090904328324c3ffe0b490ba285b143d8a09c50ae28239c15ce0cd704bb82bbc103e161f0f0f8347c3e3e1d8904248594c19f2b850c168c21943ffe94d106b08769c2c2e0b17044b85a5c19f2fd610ef375346188a8460ca68c7ffdfea2160f048f8257c14fe1f7f3a6e8b1d44bdaf36175b07234610ca0c1d064982a0c2d061e5d0fa98250c193217a512867fd4610ca0cf94d28b5d450ea2162d0f0b858dc12fefd6104ef75d4619ce08d70ff782c7dfac21eeec3a8ce0c5d6a21717059b833fdc4a1eb51860082425aaa208e106a48219c132e0be706068311458ea25ed79b093d74f0da0c1706bc87fb410aa1e6704568220cc749d551d2a887e5c1a1ee250d2a8c78241212ba510606a3945c4a21e4906228b1d44bdaf36127ae9e1b4106e0d790bf687fb410aa1e5704568220cb71220d50f7082f4416522128c728c7adc49e24f5d068d835e412f20b1b0517856bc138e6474dd28c775c107ee250cd28c7c5c2e6ed251068d82c6c138e17f511567494649e20bdec928c7df417bde25184848324de9220b490b6287b14138a15c504bb82bbc2c3e171f0ec4821242ca69b210bf185ecddf22b8510fbe827bb70a3cf9104d085fd413de24f10fd08346c16364f5d0f5d8271c1af209790667824bc11063d5916408210c3d85ef918ef7abe462b9ace20e7c8c57342fc617f550c88346c2e361e9b058d87c6c1336093b0efd87a1c138e0adb05bd82c1c3f0e0a270f2390e2413dee591060ea564418aa1e5d04328307419da0945056c87af4197a1ec30b5a823b411e9959186768f71bcb230865060e8243410aa0a35066a87b54892e09f10fb987cac2c1affe105d7859143b0a0abd04f16864610ca09ef0fbe82514188aca91052aa3a44108e0b1b566063a4618023f9f0bf4834ec3e36167b0b038761c104e0c050502857043ce22acd12dd87ed395230c010f20a8a443e76099b040387b55d921a291860082b642d429c91058d8211c7f3d9c918efdbb246146a085579b085fbb19230d5d04e97d24612120c936a0882cb42e5a1f2d0efb85e7c10fe157f05c483125d58217e30bd98573464aa086506228577d68220c0d04a28577d2e2209a112788346c1636f36127ae8281c157e0d79042aab8432e230c010432b6445f222f5110f20bf4443b6a1dc10f0885b6412760d3b330b82c6c3e3615e50b2d8341c108e0a5b6b087f446140e1607058d87c6c1a0e0847069d82fec7211f5118600826043daa0a3505fda08443e360d033fa47e44610aaf361055f76446183a0ced068d87a6c1636099b049d877ec140e1e870f2385b6415b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5a98600824241926084706238291c16361f1b064d824ec160e1f27056c85b647c021de90b96879043daa67e6c0d4f02a585520847052382c6c19360c5b049d877ec138e1f27056c85b65de520c010484829543c8272ad45548770c2f6a3e0105c483243155309090649a28442e5a53512fae82acc2b85c2a9de5482c6c12768c40de54c300412120c1d06498341dc9520c55052a879743c82e8a93956792a612120c1d0649856d43b6a0d030f2eb22a5d153cd890b96a94a391530c01060e82b642db2cd090f5e85af43b82ccc0e054c281c2c0e0b1b0f8d8211c1a768c40f794da7041469af298b6cb38451e53a5290f2e7dca6121208650649bc4a4165a172d0f968245c3c6e0b89055f8577c10aa0c4f0fbeb14a5a65209456c8874ca7c6520b1b7e9478ca610ca093b0efda63041469fd298432830741a0e08475294879741a0615b50b03bf4443e360a150ae3be4234a5316d55b08714a649e2166105308346c16360c5b0503856d43b6a088306487c4a7df1299c905c78775c3dbee7c90f67835e51c52cd894dd89df259c5256252f90738a61342a628c714c56f487120a47064d87c9c7c02b9c8d314c300410cacd893be4920a486ba15e50ff28285410e60a731f0082c9c2e4e1f27058d87c6c19360a870f438271c16f60b0704638289c110edfc929a882d0d88521ec16014917142e5dc4298600833b43c820d210b9087c8416420af50fac826f42d6a1eb50f06828b42bc679790626700a618021ec10fac85a6492d9dfc9860087b0c4b4634136be4879043d8216c13d6e75f261802172129dc79f261802086504419b29411221f112384a0f24ef92edc90f20826841a42435d2ec4829cc831a25a305f495943079315bd04be831f4555e1f435ce47b726180209090432b3625376277c924148f1243c821749050a83544bb124720dce4e34249602435ccce4fdd243f1e0a57042ab2185071209a170e4a47262b7a61dcf0e4ca55410ca08754dd8920a4d0928cc90af287f94142a08731f0082c9c2e4e1f27045382c6c3e360c9b0b4d82a1c138e17bb044385aed1592088310f962b26183a0c8f0aec8a4e57092e7f105478590c63aa4cc92eec881d4a6a2168f0fea85af5a7118cc9a3908271c2b8e0b1b0f8d822ec1776160731708323c5272090904328307417b2b84973f885764151e16432eec85a3ca2f209a514e8821e47eda09990ba8879742e920d030bd699943ee930865713887df452aa08d10afab4525369283895da4fa984142a8760cda4c300412120c1d0ac082624106e08554dd8828d419aa16d50f2e825741a06a949258087b443ce60d730bb9823cd1a12097305b987dcc19e6c9f104c5826ac2d161feb045585d8c2c1af588d4a4c2194d092b249239082855de81d1498484821941342fd61053082624106e08554dd89a125649236ad239085c9c114e15e50ff2828543e36169b0bdd85aecc5c233c30aec8795c18b20d795c24b9fc4f3d20956d924c271c2b8e0b1b0f8d822ec17760b27052d8581cc5c21e5706bc8324c17b215d90648979143ea60c435c24b9fc412ae5dd931ec82d5b70931e090f3985dcc15e609730fb985bcc1616098b04258352c2f560a1b0b4587fac3cd61609151f888757811ef8986008242411c20ce10b708299c182e0be7042a87df567120d030b81aee26183a9bb11a09879742daa0af545c4c341cb72e0b06d9c4d6e241769d38984cc826f469de5b97046370e27d2020bbec1c4c215553121f7d6ec4ca5557ac2ed89851aae6246d51cd89849d8a454e66df5898f048224c2d9a6711046682fc42d120aed0f36a640373130c0104848219529c20c1cd4c4e2625d2020b4ec4c4e46242b7a8d0925809877323130c0143448307343131e09040e8224cc3ba684927e1b27c4187a0a130f919a5f43b2609730f3682c2c3b5617ab4278877b30d1329555eb0aea26146a1ed54dd885b543c821e5d06818d25c2cc617dd32758fab4128da289f8448c4346a1a1f7d3be4bb2243bea0a3ef644d6c0c10ca0a1505398f804164e1f27058d8326c12761dfb04e38291c2db23c491ff89faa4146a55090b2a8d04be113d41169386c2263c120865044982314198a1f67046b879dc1aee0cef050f82c7d16420bef0bf1bcc242bdecee10efa87bbc3d1ebc313861828547c0281e14d84c78bc12f23fa91c9a9675c3b95f3098622821943d1eccb10b22876bc11c64fa12cc18272c86224b00ce84fa4042b6ded09860e82975d081cd099070830731a131e730bb982bcc12e61f730b7987bac3fd61e6b40a07e426902e0c1cdc84c77d42bea4057054783114103ad7f10f39835cc2ee608f30579825cc16e61f73067985bcc1316084b06a58772c19561dab0bd582dac3dd60a1b04d585a2c3fd608ab0f35bc0242c1abc090576aa6c43c12081d30e4835743ebabe412708942442d120c2505528cb6378131e09040e8224c3bda1e6d04b68764c6cd2168905f087b243d6209b15c049872416ba8c90dc04c20741126159d04f485d8c3c720cd305097c026103a08936490b7fc43bdabd710f36856743b2617634f6077fc63c120aed0b5682ab5dce216890ec8be3c36fe3d8c10ace75fc6960264d373f8c20741126684930ee9ff8d7de260f70f36825b43b26366968f8b27c42ec60a3d05098334c3e46cdf104b98202c1a961dcb3da49dcb42bc24b50e6f8c20043c120c8b0b9587aac2d12635d0b0685b3417c2170b067882dcc3d02158b0f5887b2393e3081d0fff856746b6a1dbce8f8c207416ba0d5d5f208274c3e9a4f110b0d6fbc6103a08935e78828743ebabe4105b18764c10021e090ad6a4bc412e60c8b0fa5830ac2e560ceb0b4485834b9c6550d05528764417720921056a64bc610020b0b06a5828244d520cf12c526f3c6103a08935a7882b4c184a15ad05099a544463db4f18f04a0105508209730585876ad09e357110b047e3c6103a0893050eaf90411c60b630ec9899242fd60aa505b985e2c149608cb05759b28cb9c67644dfb8e59c43ee616ab0ad585dac2bd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff5691c628e75582e25105a76c8e63f4ea780e91ce20e51872b84153c0ba4053a120adf05a7b70e610ca0cf97a488eea5c632d780c61cc300410ca0c1d0fb4823a43f4e1f7706078283c111ec83905db833e42efadd310fac720e7658216f6c41cc21952072088f05a282edb2073e901043282514169dc03984328207411261fff0bf1b4f64153a0cfd057e87bf41a2e1717059b8303c2c3e165f043f87dfc2c3a0b1d7830824fc149e0cf965f0827d5cbb21dded9ecc32441769d3d98fffa476413eab9d906b08769c3f4e08e70f738585c162e089706338219419f21df50bf38779dcbb3e319477487df4142a24f143b06e76733b21df54bac6676610ca1fff0fbb82bbc14be095f0ac7833e5f5b191d98fffbbb642dce1f77052f8257c70620a9f61388563bddb3f361043287ffc3f4e1ee7058b8225c18ce0cf97a58bd1c43efa1de6fd6cc77d580b21e9eed6cc7824155ae780f56cc2a0c7a19aad9840e830747402093b069d87cec16361f1b04cd8346c108e1f4706a38201d49b2c9f10fee830f43cbaf0d905098315415060d230bee69366183a095d5f208797412c616d5064c8250c1379a8d98b778267c2feac058f86cc30747fe23608e86cee42564e190d9860e87ffc14ba0bc30b4b8343c2ebe0cff0affba1042fc6b7590f9f877d55d61b7598b9abcd852eb3ab694a74ac204103a21f52cb09ff8ca8c20b0b04b98322c17161e1b49ac8284c187ae9e8c9acc2074112608a30b9187f8d93e21d93041eb7ba43cda1732d6acc26841a9e8931041f87df449e20d1b0b8d8226c16361f1b064d857d412761ebb04e385eec16f60abb6e2c887d46ade9d692b1282194b2c27fe32a3082c2c2e16097305b98322c17160ccb0f658562c155641f7492c85be594b2164310dca91842bca176f121a83465e241ca598ad7877657ee20a2f04419471324b3081d0bd882a8c14268eb1061e85d745cdddc598432a53a4128ab45904418c7543bb251c4da2cc28bc2bb20d795c24b9fc42b5e16435230977642eddd8598432877a560b216d90ff282cec7fd234dcd82cc220c3bd21f110b6c8a9241171c059edcc8219c3f2e17770efba7e6611ee8ee95dcc8d0c410ca29554dd89f08c3b6eea61050aa1d8410aafb99dcc4828d3773324f10edb76e67eb320b1504f387b5c2f3e3831054fa3ba410ca158f0fbe8a555d4c29bb1050a9f08d0ec208555cc482a7ce71a2955051a7d66618020c1d498c82a542d2a1e950af38275c10be0b810620821d42d3e0c45658c82685b9321d8f0fbe90ad5e5321d9f3424b5a642d9e0d795c24b9fc4165e21b904e382c6c11760bbb638c75a66121208831a6e8b72c138e0891058d85b6c1a0e0b270ba49fb1418861f6d047a7ca6619da090d79b0bf264165e097932698fb4c2d9dfc9986768bb4c4371dc99843287f94142a0a731f0082c9c2e4e1f27045382c6c3e360c9b0b4d85d6c3bf60a070ac38271c2f76087b0b5d8763c3efa16617b8c82435e6c2332f325d8220c168616cf0aec835e4c9a60b2f31ec827e5d0d1f7198ecf9a1254e3216cf06bcb1c634e3308831aed71c662d9e15d95c24b9fc4165e164331ec977643f5dcb19d98c96724722ad318d98cc7df43b1dd319be5a9672326330c45418c78c671dd21f7d1278ba9830633f7290486b0ba41342d6e90432be86417ce1dd705c7bd2c50c329bb121ae857943fca08731f0082c9c2e4e08a7058d87c6c2d361ebb04e385eec2d76ae190fc18968c110615d90f67835e4c9a6172f064c821e35c330c1d0f2e94d4463aa1dd90b97825e4c9a61ecf05f48f5630c3315bd4eb47e866180209094774af06411c20ce10b708299c183a1f7d4dd8a2e25f8321e5d0681831556711fc198fc1989d378330c01048482074183a9be90f98832c414ae1f7d4eb48d5bd3762afe904b1830f593e2095d0f2e87e0c2daa0865064982515d0d209c70ae382c6c3e361f470b3d8209c137a0c590f028301417a61e62d7f4c2194183a0a135f208348d93e21fdd04a2879741a061fe9062a85f74cb621e04cdf4c93c53ad215bd0600830753762356f10fabcd8573d20a135f208348d93e21fdd0f2e8340c18aa62e106478a4e4c9a60a8f0b218c754138e64eb058d85c841a4227c0dcf4c2074187a1fe374f4f27c42eba0b63044996584ffc654610ec985c2c155a0b730ef682aac1a9a0c8cef74c78241126675105999668c2d118ee98f4daf584133680c0eb74c242419260b2d0b9687cb4122e1e3705c48577c189e0c1d1278b14a42e361e9b062a87c6c13360b070f23a3ca385d3a4e90aefb89c417ceab690adeb36243bae0b8f4dd89df2410ca09451fcf653a63dd659d73424693a61126d5690ade87df477021e7d043e8211c148e0b1b064d8271c3e4e0c4f5db487bac13d615eb04b982dcc3ee60c8b05f58586c10d6fb690ec9828cc3cda0b6323c8877b42b0616430b569370bf6d317236fc06eda62c261e130bb18228d1cd1ab69840ea75a4960215d10f3985dcc15e661c904b987dcc2de61eeb0ff5879ad6fe19d699ab78f5bc2c261e13173785c8c15466948eab4c300412120c1d77348238419c216e106a48a55537627c230533a45a42daa0bd50f2e8340d67119169860e828d418aa1e5d5dc487e0c2e060af518948968bdcd3b26906278a555f4d18e69840eb27c42b3a0a6b0b35825cc3ee61eeb0ff5b2483f4d30ced4dd89f08de4d23e01059382c6c3d0e0c2cf934c33b518d1b26986008242410cac0690f98832c43c92295566c4a6ec5e8d20a1506769f08d18d32ed323907d1a6183a0ad90b6c87fa43cba1ebd065e878d5d0d21dc7064d8261d8751e869843287b0c2b861fe51f0082c9c16360a7b0fe38ab342c09c06984848324d3f521f2d5da4821933f530909060e8324c11a2cba9068d85c6c3d36bd612b1282c6c3e36099b059685cb412760a0705838791d5e51cba9848482194192683a90596b36253762094539d070ea619da0c2cc1d4c2194128a09090649a06a4decae5a91e24a5b041276172d058dbf4457951) (ReplayFast.packedGroup 6 0x16d90ee38ffc44911e0c5860ebbe142fc617b3049d834ec3e760b1b0f8d8266c19b60d7b06138351c100e0a351ff887b542daa09f10f2e8278c3b0a0d0305d785f7411c60d2305097cd16108e1e47058d8266c12761dfb0f4d828d4ac4a69c0dea2c2424183a0c93632287735ac8a16c50ec48263d828a16611278829841a361e9b058d8266c18b61dfb05038271c3c8e0c350b6a879741a061ec31c49879d567b1c145849a96c843bf60807058d8266c1a3608470f9da391610caf909050a8fe7bac8bef850bf185ecc10d2f598e322fbe143efa1fa90be683114131ec044f522c7fd410d29c457942bbe142fc617b37e22877bc2f1ea2890fbebae83f88bef850bf185ecd96419c458ae6bbe13d88b0c930b1685d4c2c2e0a370efb85fdc3fde179f042f821fc18fe157f0ebf821a5df0a17cd06229c1fc2bbeef850bf185ecd808a1e3f0efaad043808bf28577c285f8c2f6617350606bdca3df0b1fff0fd4a2c851d829321591cb6b043ffe878541c2a7424116d8785843287ffde50a0b7705078783c2e1e088f04fb96a8c176e177d067c82d15e7021fcd067b60e1610ca1fff7942b1415fd0a09ff0aff87cdc1a3e095f06af829fc3efe09bf0eff8793c168a086560c2a61043c2a4fb1059387c9c16360c9b049d8226c148ed7811278a3103830b1fff0fe685f7bfd0b08657942ba405da12ab214360a6c85a642c389556082b7c169ecbe104fa8eea52af20a1525c4830fc3efafd61042aafe8452aafb98f942c2434139af1050ed982ecc2f66166504b285d943eca08e54760a4c8564728b21484285e5c3eee0bf7060782c3c65b233f105f585fac12e60b730585832ac2f56178b658287bb413daeaf9307b642163ffec5054042aeb043efd8085c982a3c15da12ab217480a1b053a120adf451c63c163ffe09ff0f9b8257c14fe55e719f89ef1417d617eb04b982dcc195617ab0bc5b2c16fe7243d70b769e1dc88ee4f30c982c7ffc13ea1eed04f6bd41413fe15ff0f9b822dc1a3e095f06af859fdf209f505f684ba405d5829d094d9082b7dd209c5058fffae10411fdf9058fffba41414feb081307b7a417d2020b4f1dd4b6814187df1058f0487ffdb80a0a890ba287d9c19ce1757046b879dc1aee08ef067787fbc143e091f058faf0142fc608697502827d43bea15ef0f7787a3db40b0865067cb9763d40b0865062287a3de9620cf97102832b5b96215eef102c7fb42f5609730f3992c04dbc1bc058434a2c83b80b1fff4dfc858b4142e1e17061b858dc17ee081f0fcf85efc3f7e0a7f0f3f825fdd00a086504a28213bd00b800504d0821a50d8217e34802a24c4109d90058432827d4109ebbf914866001610d286c10bf1adfe413ea084f0bfa858fd9dc2c27104ef6dfe70ff2d7f98b1fb3b8413be290d61388213b0ff308650427aefe619f2e31904ef66fe63ffeba790fc28359416cae8f904ff857fc112e0c970f9b822dc2c1e1e0f068f8257c1abe167f0fbf823fdbaf20b3f7590877fc3c9e1fff0422835bda5f2aaf9194c821943ffe775d40fc858543c2a1ee505f282de43ef21eaf0417babe480cd81f98600b6d052982093b069d85cec16361f1b0b4d8346c108e1f4705938351c1a4e4fb15a409bbec146a52fb052a8f403d5f3b081296b6abe63ffe09f52af385f7c9602d500e97cc26846532c2f96a809dd7385f3be81060e87ffc2fbe24f1068d8226c3d360b1b064d8266c127609470b1387c9c3c8e4fb15a40b84e4106a15e9281299a9bd1f30c1d787c82974188ae840f87cc21941926a7790ba98585c122e0a370f1b85fdc10be087f063f855fdd582dd790bf1878fc189e0cf97128827d580b1a779c2bcb15e576f20c450b7f6ede7baf2eb7904dba75e3d6f308654ebc824c4174e1f570b6b834dc196e0bd7062bb91e419f209f5718c8575bbaf317356770675e75af20c454d906b5e6188a8ec1591c87bfc15be15b74abcc2d3d147209f56e1c715e6188a088ec2bcc300410ca0c1d0bf1859cd2642b239748087da411d20ce90bcb82ddc3eee0c0f050782c3c19ee0b7d773c830355cf1ee79dcd085bdb5cf308654b3c877d42dee6f255d1c82edb2cf355e77d3caa284960279b50b7b7e9e6de4a0864dd3cc21a410021fff423c832041502093105d385e5c3eae16d7051b824dc1a6e1f37065b82add564217e34a3c827d491be0865062b833e5cbb215d6ca3ceeac5c8f30865062b833e549618479843287ffd21b2f7b9054b87a5c2d6e0b0f0b8f87d7c2afe0aff04ffbfee500f2c079867c8253b00f3f49104a77fee613ea094f0432833e4ac4a1df50b9fb8c643fbdf7b9843287ffdc7721e690bd38219c3f2e09770bbb877dc101e160f75dce4c842fc61db7067cbd24413ea1df54fcc82bdbc7731fff601ca3b0564729639045b8783c1a3e095f06af859fc3efe08ff0effae6e413ea55e7258087ffc53ea43233bae6e6e76c72173550dc879e410ca1fff0f2787de4105e775d38f3ac2058271a1b98fff85f7c3c120865060e87ffc6d321e4f05a2bd8e58272426727d8ad205610221f52cb09ff8ca8c20b0b0b8587c2c12e60b730fb98322c1716164b0fa5833ac2b1608eb0b0d82f2c83eee13905ec87b650a72bf391278820d41a361e9b058d8266c127609470f2387d641a32a0b90f2e87f74193216990f57835bcf79208a505788764419ca7d233b91682e611260c930fff82575a671bf39860e8224c19261fff0b6c824ec1a76173b0f9d82c6c3e36169b04cd8346c3f7608470fa3859ec1a8e0d270403bf4e43cba095d062ab4ce615061e030bee8348c1346dad93db17f4e618020865064985b54146a0a550f2087a64a5f6162504fcaec84140a1f53048995a9b0a7321f52cb09ff8ca8c20b0b0b85825cc16e60c8b05c58562c83ee15e9709cc7ffc970e082ee09cd579cb42a7bc525808cbd42c120c8b0ad8825cc3be65d24fb1cc57d4e32db6398fffacb04167d9639ed1c82ddc3eee17f70607ba8e59071ba39a75a87d63b4739b217560aa8e3d47317f5691c6a8e7af02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f790f57820bdb72a4b010ad0879cc1ae6f86104b982dcc2bea1eeb0515bbe142f668d095b4abfd93b72b6af5749266e5617eaf28577c285ecdb42ad69504d092c042b421e7306b985dcc11e6097305b987dcc19e6098b0f758292c11960a2b04d582bac2d161e4b0ff5822ac2c1ad9950adea3423b32b08650fffbbe142f66e1a54684944942ba21ed10568ada55fecaf589041787b6411c60b6306b79b034b9c616450adcaab643d5db695a8de82073ad2bef850bd9b8695162a0a6112788346c2e36089b054d87a6c16361f1b064d85a6c1336093b0f5d829ec128e17bb05838231c13b60abb0f93831ec3c8e64dd4a7498774ac4a0c1d0649bbe142f66e1a5404aac85549b215d964f887f743cba1fe90b3185f741906246d317487d4cea8a0d43053c6025612120865060e87ffdc34a1eaf0eec825e5d24a082f28e2857a42c4a0a830fac834e43cba09b5044885b54197a1749057a826a411e98b15f7c285ecd23920865060ebbe142f66e1a54a7498775ca2ab2152b12857a42c4a94c10b6c828d4127639dd0b6abab63ca2b1fff0417835e5d24a1eaf788a82c6c1276086570d2825156e82ff40f88ac2194183a0c930fffbca15df0a17b370d2822ec177608470fa382c9c2bb2a4d964f887f74128a1e5d4a60bbd04c9f60c8306b787d4c1a865dd8ed0afca15df0a17b30afa9ff8558024b0175b06c85610ca0c1d77c285ecdc34a881512788346c2e36089b0f4d82c6c3e360c9b04cd824ec128e17bb046387c9c3c8e64dd4a749877549b2c9f10fee825143cbac8d1170962057df0a17b348e482195df0a17b370d2a53a4c3ba0945556c6ff961212086577c285f8c2f66e1a57622833e50fca09490f8bb011503a21df50ff361f97e50ae1a565f28335c3c3ee2250bf76af97e7ca0b8ee5f2c2345bbc98be58fffa7793e7cb1fff7942b86943c9e0c4f05338263c2c9efde5852bb22943f1ddde5ded2bd9933bcb0b770bfbad6943c1dcde5860e8324c3ffef285052e8288c2c461e2304918794c12a609970f5b857fc3b7ebda577c285f8c2f66e1a5731287cfc107e08550606ab5641a9e1f7d4b72835e412f20a2f0ad78220df2cad85976b28c7532dcb081d77c285eccc5c20a2f517292c042b421e7306b9be18412e60b730afa87bac1456ff6528dea342345cbef850bd99fdd42beaece52b12a13944ec1ece5868cbbe142bf2e9250ad787c642ede08e305789dc646d12eb80c272fca15df0a17b3049d87cec1636099b045d82eec1af60807051a8335529d2ff653fba857d568b1ff658f04bca15df0a17b32580856843ce60d730bb9823cc15e6f86104b982dcc3ee60cf30b79857d41316084b06a58772c3b5617ab050d828ac1356168b0ff5822ac3cd6bc090b0682bb4e31a35ed3c6f7b5961802e1a504e38771c16360c9b068d82cec2ff61e4113b085a841469f965860082195c34a0a151a6e8271c2b8e1dc7058d87c6c19360d1b0ecd8581c2d0e17fb3def828d43daa546f0f20876343e221de90fe07d997df0ae2650be6b9895b4caf28570d285b7c2faedaa5051f76997e50aef850bf185ecdc34af1296022827d4171e1dd745f078996180209090432830741926f28577c2b86942bfa0bfd0bfe85cdc2f3a1ebf0be682f7c2c9e1f7d7312834fd8f4a0c0d042a88ab4138e15c70ee382c6c3e360c9b068d85b6c2c760a5b0b0382cec49e215b505da897542f5a09810ee085d242db208d9050a85b942c8a6d750fcc71e961802e1a5069f8303410aa22ad04e38571c3b8e0b1b0f8d8326c1a3616070bfd893c4176a0a350f888db5b7b4b08650f3c833e42ef29c4577c285ecd72129c70dad2c300410ca0c1d77c287da411d20a0f0b8785f34de4a086505dba469419ee0c0d0fbeb74c4128a1f58c8d2ff1142dede1a5860e87ffc162a165d0f7385b5c2eee0cef0fcf8597c3cbe0d5f0faf8237c10d208654300bbe142fc617b30be6b989551b1daa5e45287d9c2eae1e7704778307da54a0869495274a96188aef84c952fbe142b9a086577c285ecc3d1e0cf90fbea32942bde94a50efaa6c23194bf28577c285ecdfac2b088ca52c2195e50aef850bf185ecc948615ef050a8f8043beaf4b15a587229610ca081d605285a741a2e09377112833e4149dc0a58432bbc94142e0c370afb9267d5049ef258432820752e4a099d054b832dd80f2a824cb92c2005624abb25619282a043f52a124dd92c200410caef850bf182204686a1fa90633833e43efaa3250606ac893464bfc450bf370c9610caef855412879e419f208f90bbc8311410d2158f77c285735df0a17b3297ab43642e6a09a14e38857d480ae0a8f7492fca15df0a17b33424ae125cfe1b1258bd382e5c3f52ebb90432684963c121fff7942824c416120ba70bcb87d5c2dae0a37069b87cdc156e1fd753128315bcc4b17357e226989610caef85067c85f35df0a17e30bd9a9ac413ea92250aeb87df5644bfd61042ab7623244bfc4505eb78896103a089377c285f8c2f66a825064e82a7415fa1efd0ac98587c2c3a0b1d7830824fc10aa0c0d477494b8418020c1d74128a5557511e8258fbe8293b504bef850bf185ecd7f8a0aef05cf82d7c10d22c957fe2827d533b1ffc5fa488563b7f8bef850bf185ecd678a081f0f3f821a42f9adbc543e282684109e290d0fbeb3f430f8bef850bf185ecdaff1dbc5842a830351dd2084f0fbe893c452aaed88d9e2ff71410d2ef850bd987734188a94e91b4e7f7161212081d0649bbe142f66ea450b9a82154181abd450f66b1915ac8a1ec504e2821242ca6098f0fd483115258a09a1127887e84c3ba68490b8d87c6c15b60b7b05139589413e2dac5736282ebc11c60af13b8caf9041616c9f104b9858f5d701e6c5860ebbe142fc61d8504c285af413c5dac5f942bbe142f666d9150c49b5757c820baf04b187613258b94e979a295895118a0c1d77c285f8c1a36171b058d87c6c12761dfb04e382b6c3c760b7b051389d84146a1ed50b6a827c43cba09e30ec28340c63aa1f98c462f83151c8a) (ReplayFast.packedGroup 3 0xdaa50f777cd563ffea35504ff829fc3efee154d1aafca15d88af555067e85c5c166e0c0f0b0f833fc2d7ea6550eef7d557e50ad95505e187a5c2d6e0b0f0b8f82bfc2b7ea6550fef76557e50ae1550f0b858dc17ee081f0fdf825fc197ea65504ef78557df0a1fa9062287ffde50aa125632a835843b4e1fa704738585c162e08970b4b8205c3bcea655f0d2b22938cabcde545f287ffdd4aa17df622aaaf93d4ab0c937622ac95416a61f1765f26c9561212086570d2ad15419f29c5504a482f9d808ae6250ff367157e50ae1a565f28335c2fdefdc504f76d157e50ae1a505c78299c131efde4e22ac21943ffef28577c285ecd7fca0c97045b8347c2cfe08ff04dfb9894167e08554dca879e416f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa655047b783563ffef2856baa8279c3dae1f77047782bbc2f3e0a5f04af85d7c2b3ea655054f75d563ffef28579aa85d1419ce08d706bb87fbc143e091f058f82fbdc34a) (ReplayFast.packedGroup 0 0x77c2857343ffef285706a879a410ce1f970f3b825dc3bee080f0b078343c3dee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 40, 65, 72, 87, 97, 152, 181, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h40, h65, h72, h87, h97, h152, h181, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b36 b43 b48 b76 b90 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
