import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(11,false,true),(7,false,true),(3,true,true),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(11,false,true),(7,false,true),(3,true,true),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275125763) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 1187857)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 97316511015049)))) (.fork (.fork (leaf 97316510998665) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832446984199))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 2080595987))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56628003266567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 31338833174537) (leaf 31338833158153))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577765) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 61027123585067))) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 44535120453641))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 57730333810761)) (.fork (leaf 48933703852041) (.fork (leaf 99135754527527676485877828) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388872717) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130306155323533) (leaf 121509793800333))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028331806791) (.fork (leaf 52232238784527) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 122609439694991) (leaf 122609439662223))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 101553310987325458780586000))) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804116066455) (.fork (leaf 1777753) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243881)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084202577))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 65427854778423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 136905775554793) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4227341))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4227409))) (.fork (leaf 4260177) (.fork (leaf 4292945) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4325717)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 123156980039726) (leaf 11677818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 12080078900) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))) (.fork (.fork (.fork (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 4496580611) (leaf 20342374440963))) (.fork (leaf 37935634227203) (.fork (leaf 21441483431939) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 109412615250051)) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 113811198828687)))))) (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656713)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 28039358603267) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422878472489566344) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 10537361555) (leaf 14698127515)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 14698373275))) (.fork (leaf 51129505521691) (.fork (leaf 51131384569883) (leaf 18144022454295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 105014032031887) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 87046200935750735069642768) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 1417261))) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131404458746023)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702322458773) (leaf 34638307680295))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 35737953558581) (leaf 66524816023607)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 67624193450011))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 1564735) (leaf 4362543137)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 46734143692805) (leaf 46734412128261))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 56630687883271) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933166948361) (leaf 128107668906181))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 139035177109791426989342916) (leaf 52232238784583)))) (.fork (.fork (leaf 61029271347279) (.fork (leaf 61028331806735) (leaf 100949364644899552838074382))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843385361)) (.fork (leaf 114912858317001) (.fork (leaf 140848787191137255437123730) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 135804250415303) (leaf 142057860602721072089546950))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 123709622509769)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 69825364418639)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 16309346531) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407143526599) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590573) (.fork (leaf 110621361574202983892762670) (leaf 70926084202605)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 67627817787491) (leaf 67627683438675))) (.fork (leaf 138005018599603) (.fork (leaf 68727597867109) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 8523849851)) (.fork (leaf 16980599027) (.fork (leaf 17114816755) (leaf 16846315755)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 141304224768245))) (.fork (leaf 139105067180221) (.fork (leaf 69827243728959) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 70926621089857)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4243739) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4309289) (.fork (leaf 4276535) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4260167)) (.fork (leaf 4309321) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4473223) (.fork (leaf 4506027) (leaf 4489645)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4424125) (leaf 4506061))) (.fork (leaf 4407763) (.fork (leaf 4407767) (leaf 4522461))))) (.fork (.fork (.fork (leaf 4473319) (leaf 4522491)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 11543207980) (.fork (leaf 116559775957036) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 13087653934)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 14698266670) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 12080472116)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 136353133035596)) (.fork (leaf 14698578004) (.fork (leaf 16309190740) (leaf 136353669906516)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3f181f1a078d0dc605c6c07183b1a0d8c058dc1318031a1e8c0e8d81a306a341518051bc3918191a048d04460046c3e181e1a070c1b0dc1618061a1d0c0d0d81430243402183c1be0e0c060d05068083070360c0c040d04060006e1ff40ff503fa0dfac17e807ea1df40df5e05f409f500fa87bd03bd606f41af5057a017ae1cf40cf5027a047ac01e83eea0f740775f86dd02dd406ea1d740d75815d025d402e83ceb839d019d434e814eb013a0e3a831d011d7821d001d43f6a0fb407b586ed02ed407683b6b836d016d41368036b0f5a075a81ad06ad7c1568056a1cb5065a025ac1168016a1f340f35c0e68366a0b340335874d034d40a68126bc02683c6a0e35031a051ac0468386a0c340435c1068006a1fd40fd581f506f5417a807abf8775037540baa09d401d587b503b540da835ab82b500b5439a819ab026a046a803507d5783d501d5436aa0b5403558755035540aa812ab8055079541ca80cab0d2a052a809507157c18a808aa0855002a0fcac1f280f2a1b940b95c07283b2a0d9405958265006543d281d2bc0d28352a0a95014a0e4ac1928092a08940095c3e281e2a07141b1582c500c543a281a2bf028a048a804543c281c2b030a050a808507057060a020a8205000561fe40fe503f20df2f05f201f2877941bc80bcb04f200f287b903b9703720d7282b900b961ce40ce502720472f803907d941eca07641b6582d900d943ac81acb81590259402c83ccb0732033286990299780990719418ca04640865801907e941f480f4b86e902e9407483b4b06d202d2826900697f87a903a940d4a1aa40aa580a9072941948094b8229002943e481e4b03920d9282c900c978749034940a4a092401258789038940c48144b8089070941848084b0412001287f103f17c0f88378a0bc501e20ee2c1b880b8a09c401c5c3d881d8a06c41ac582b100b143988198bc0988118a00c50fa207a2c0e88368a0b440345c3a881a8a054409458051079141c880c8bf0d220522809143888188b02220422801107e1707c203c286e102e1603841d8506c202c2f04c200c287a141d080d0b0d42054280a107217064202428221002161f040f0503820d82f82c100c143a0a0d0405058241004143c081c0b8181028140408380b0602020282010001787fe03fe40ff21bf80bf980fe077e41bf00bf3827e007e43df01df3037c0d7c82be00be7f0e7c067c813e411f001f30fbc07bc81de06de705bc01bc875e035e60578097900bc0f3cf073c033c869e414f004f30e3c063c811e021e7003c0fdc83ee01ee61bb80bb901dc0edcf836e016e4137201b81eb983ae01ae43570157380ae072e419700973045c005c87ce03ce781ce06ce4167203381d39834e014e412700273878e038e40c701473011c0e1c830e010e7e083800390fec83f601f661bd80bd901ec0eece0dd805d904ec00ecc3db01db206d81ad9e0ad802d90e6c83360136608d800d90fac07ace07581b5905ac01acc3ab01ab205580959f00ac0f2c839640cb034b3052c012c871603167022c042c801607e660f9807990dcc05ccf01cc0ecc836640b30133300cc0f4c83a601a670d4c054c80a6072660c980499044c004cff87c603c640e321b180b1980c6074641a300a338246004643c301c33030c050c808607067830601064103200181fe983fa01fa437d017d380fa077a41bd00bd304f400f487ba03ba7c0dd035d20ae901740e74c19d009d208e800e9c3ed01ed207681b6982da00da43ad01ad3c0ad012d201690f340734c0cd034d20a680269c38d018d204680869801a07ea41f500f53f0dd405d480ea43b501b5302d404d4806a07aa70754035486aa02aa602a81ca906540254f0454005487ca41e500e530d94059480ca074a706940294824a004a61e280e2903140514f808a070a4185204280829800a07f241f900f9386f202f2407903b9306e402e482720072787b203b240d921ac80ac980b207324199009938232003243e901e9303a40da482d200d27f0ea406a481524129002930f240724819206927052401248712031260448084900240fc4f07c403c486e24171007130ec406c481620262700c40f4483a201a261a880a8901440e44f832201224111200881f0983c201c243610161380c2074241a100a130484008487820382781820282404121c080c0981020202400103fe383fc01fc437e017e301f80ef8837c017c7e09f001f10f7883bc01bc61af00af101780e78e0cf004f104780078c3ee01ee207701b71e0b7003710eb8835c015c6097001710f380738e06701a7105380138c38e018e204700871f00380fd883ec40f60376305d801d8876c036c702d804d8806c07ac60eb006b10d580558f01580e58832c40960116300580f9883cc01cc70d98059880cc074c60d30053104980098ff0f180718818c4146004630e180618810c020c700180fe883f401f461bd00bd101e80ee8f06e802e88274403a03da30768036886b402b4701680e6883340134608d000d10fa807a8f81d406d4416a203501d5183540154412a002a38794039440ca034a30528012887140314781140214400a21f900f9181e406e44172007238764036440b20132300c80f4883a401a47e1a900a9101488724032460490089100480f88e0f1007110d880588c06203a220d100511e091001110f088384018460a1002110e080608e0410081100080ff0c1fc00fc21be00be1f01f00ef0837840bc013c300f00f7083b801b870d70057080b8073860ce004e104700070f0fb007b081d8436c016c301b00eb083580158704b000b087980398606601a6105300130fe1c600c6102308218001861fa00fa103d00dd0e0ba003a10ed006d0c0b40134201a01ea1e0ea006a10d5082a800a861ca00ca102500450e00a01f2107900390c3640164203201d21f069002908248402403c43071003108288008870e10061081080208600201fc107e003e0f0de005e080f043b801b8302e004e0807007b070760036086b002b0602c01cc106600260fc118001821f4107a003a0c3680168203401d41c1a800a82094001418790039040c803483c148004821c4106200220c108000821f800f81c0f0037020b8003818760036040b001303e01801e81074081a006a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae711144e4a61c460cbb06dd85e6c1ab60c27055382d9c17ce095d06ae888a6160637489e14c2a2414da0d7504238391c2f360e5b065d83cec5f9308890784839c454113bc99c488257257930a891d2488d2415e20ac9065d836ec2f360d5b078382d9c17ce3c0115248202465913ac9863082584536132c984728e32410aa297106c283d8c112538c984728264c164a0a0505698304c1125374984c982a4c19260c3304d982b4a469336490bcd824ec1cda0f0892a4c3184110139498679837cc1a360c1b0bc98310c1345364985448ae2411c93a4987388a9261cda324984448ec446d013c499b7882d0258930c01054482e6c1976284985a083a4415912049860087e6c2ff60b4105e0837041c092b89865d89c046a6123898fcc836d417412d89854483aec18f625e105644a62618020a890472822c41db609db05ed85e6c10b60e5b05cd832ec10f60ee70bdd82a1c124e0b411e008ec2415920c6505788c4c276130a8904728264c14e22909071487fb44a130855053282b4a521308e504c9824a41cba0ca511704d8261a32083505104e8263fda0ad29504c2bc415913209865e833ac15d60cf307798346c103630309404ca1c416b9300985448239413260d6d05b682b7c13de096f062e83d144742330096f8c264c66020889052d889041bce22e090f8c5fb44b413ef1849d85e6c100d36f1854482e6c18b6179b052d83b6c6c013cf185f682b4a59e3224107844d3c616ba0e9304418320c114530f1864c8221241e30e5b04934fdc62fda375097b8c30041dce0de70bcd8296c1db60c5b04588b5c61b220b409ab8c357461420ad29cb8c2a7412b9297185448239413260c65053282b2415a60dbb06ad82f9a64e3179b0773489c61d26178b068d82d6448e30c430bc94e1c647020a4a9438ce2c41dba08a31f98825aa5f630d3305694dec619120f65068d8326c19e61ff30fe58322c4b6135b18ff58228a4b63084905d283852536308011d908220243630b9b062d85e6c14b60c2706f38a10255631fff04e683b34167d3cb18fff8395c3f9a0ed69258c3bcc195538b1874982f0c5b8238a10bc94fcc619e61fea9798c3cc411620ad111184ecc611a20b409598c22841aa13331867985e2a46630ac9042a8ce84197535318544832ec10f60ac91898c3a7415a20ba89f18c32241b7209b907948354274631793077182aca6463098d0706488c62f220ac89e18c2ee41db20b589a18c32241eca1fa90bd482122606308a31018c2f0c2f253fd187ae8dc843f8620d093e8c3d741b6a0ba105fe8313247a30f5d0bde821f41a6535d186008308c189a1fb306d0826b417693ed184a1824641c7136d187bc83d924da30f5d0bea823d41aea34d1077e82cf259a317a50bc94d3461eba08f506ba82af41d1a090c9068c5ff43f653f5184c98388c7e41375185ed8cd841cb60bed19a8c249c1ab923518600891442fda25a106ae8296c144e0927062d82cec10b60e5b0bdd82f6c12520a7105a08238412623451855083c2248a30c0105448ae4411c20ee105a08316c56220a5b075d82b2257230a891b488890412ba0f0906138249c2f360e5b065d82f6c7d230ac90654824c26d230a8904c98c24415920cbb06dd85e6c1ab60c2705f38e2461aba0bed11704c246151209a90754824c41e120ddb1d88c296c16752b1184c982e6c18b6179b052d8309c1bce3da112d04a4461eba0afd067e87eca7c233a810444837e4120a0b709d08c32841e612a1184728264c19760dbb0bcd8356c1e0e0c2705f3821541aba095d05f68a1826fc30a890472836a460c2085505f683a1c1aba0d5b0693497861d3a0ba89cf0c3b742f0609a298f0cb604159121e18564832ec1b76179b06ad8309c17ce095d1170c2a7415a53ce185448239413260ebb06438389c1bce25a10564825741b52099d042a8ad8612660ad299b0c2a2413260edb05ed85e6c1cb60cbb07738249c15920ad304ce825726cc3096505694998663420a5b12d04a98618020f5d05aa8235416be17ed06ae892841c1928618bd982b4a60c30a8904728264c133a0da90569821541dce33a18bcd83c1a47430a5b07134f68612ba0bed1ad0c267415a525a187138379c78020d5c98d0c3d74114e08e7059e8da8611260afd05494ea862f360afa9550c38943fa532a1876a82fd245430f6507498ee047b8209a29250cf084118d38a185b5837cc1e3530a18773882862f360c269f90c20cc1e852f21874c823f26e430a9d0fe18313276430b5d0749823cc724239c09e90c2d741d260f0b1e608e48619e6088306418ac0242430f5d055e82ef4152536218bd2826e24c433b811c104e8861002340106444c886175a097e9110c216c19f53c21842d8289a5843085b0bfd4d0862f360b9b05a04e08616ba0e931be08320c5b822f810bc94df061eca0b5d07498328c1d4608831ee0c29cc2f252dc185ae83a4c19062d409ce0c3d9416ba0e930479827cc2fe60cf306f987fcc3fd60f1b04758ed0279830f6505ae83a4c1e16088b0645833cc1be61ff30ff582dac19363b419dc085e4c14e62f8107518b50613860edc9aa0c32243ffe0a9f04244a5061e3a095c98a0c25741aba3e41874e85fb41591364185448239418d20e6905644c90619760ac89120c24ec1676179b052d83b9c1c4e28419e008257260830c89074985e242f252f8187b2829cc170609a29dc0c3d9418e60bc3075148e061de6081a9ec0c394411012d818bcd832ea6b030edd0440823ac3fe617f298c0c5e0c1be921818414835727d03178306514ba06138608a29b40c379c78022c809d40c300418b60b3b05a0827c41e112c8186ed83aec1c4e3881845883cc41512095d06ae826a414520ac89380c319415913b018bcd82e6a56031feb06514cc0618020c5b059d83c24111209f11c80c25c41681290187b2835e41d71210187b285e94178617b89b00c3aec1e623a01856882b2254030ac905a882d0244031f830fec4f00611ca300104c94d0061102084904f9837cc1115300184b982dcc15a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x343586008268415420e78941ac300415120f31045883d4419a2284893eac3c2411122bd5860083cc411620aa106e082d026bab179312eac3d941786362094eac7e44116131d585ed883c41ab93ed58600827341e6208b1046883a44168132d5860083c2411120cf11c804d356124a0a6e926ac3cc414f228d59d5083b6a61ab0c01079883b6c2f360b9b043d82d0419e20ba899aac33cc11e625149eaac84845aab0ce318d04d556151208e51e708296c16760f09075482aa46cab095d042a8349c1ab60e86992ac2a1c1cb60bda9e2ac2aa410a92c5587548257268ab0f5d06ba83bf411e92855854482e6c18b6179b052d824ec184e0ebb04448ce56784a0d5c91cac7ef416853d9584c8822c25b2b08891d88896824b2b08e504c9832ec1576179b042d83c1c184e0d07042a825742f660b64914ac2a2417360c5b0bcd8296c1db60ebb045882e4415913f1585448264c18b621b1052d822741d760de712d08e8241591351596e08228a4a2b080104b089522522b08e5067c8303a422b08e5067c8325a5c2b08e5067c83cda4c2b08010fd082984110132159fc28a192442b27f919024f05612760b3b045d85e6c14b60d5b059383b9c1c4e0ae711424df96108e0a47072385e6c14b60e5b059383b9c1c4e0ce711424e79618860dd894f2c3c6c7f5131e58479827cc2fe60cf306f987fcc3fd60f1b04758fea473c13ce587ae8256c684a0d5b06818240c194e0b3c9072c30641bb13f65864482d741d261fff0bc98212418860dd904d18228c2fb20c19044883b741d860f4c90b2c20041eca0b5d056e820dc17ee17ef1962822041d4a0c9905798d49470cb0ef30be54a1966f4a0c01073688494714a0b409bd2c300415120f5d04c983ba417d20e6d1e0c82b2419760abb06dd85e6c10b60d5b049d82fec184e0a3b05f383c24120a095d0bf883d8c555124a58638838b2714b2e4516a288212614b080104798af141a4208809b92c2d7413162dc5190283b7418320d589e92c23cc19e6080a9a92c2d741d260ba30bd183212624b08f904874849615120b9b062d85e6c14b6093b075d8968411123c25841482b22584b374904ae4d09617360c5b10d885e6c14b60b6706f38dd244b4137c58472823e419f21fce95e2c3d2c17960af904424f71618322dc096e2ce314100135c587b283a4c11e609f30679837cc3f961feb044583c6c68623fa912824cb1611ca08f90fd74f31611ca08f905d74d31611ca08f905574e3161ad60f6b047583bcc17e61ff313a24dd1614b631a093a2c5f2c199617f3057c8220411e2088496a2c2a241326093b112085e6c19760ee7113482b225c8b0a8912d08357414b60c270513837ec2f36085b06fc832ec2f7620490564835c412513f85860082a246a0a0ac9065d82aec1d760dbb0bcd8216c14b60d5b049d82fec180e0c5b05f38bc146d0b208505a049a161eba0bb5070983bf41e25228587ae831b41aba095d1ba48e21612060d03059e4c21611c60b3c9042c39b412e208889782c30041eba09930774827a417d209050fc283d8c43d1350587368abe24a0b0e1504518389440613105870982cf2420b0edd16e0836642f7136058416828b41ba60dec9502c7e0c1db9320585ae8300c41313c05840082d7410c20e6104408a6c42fe60c03050187fcc6ff308eb076e49fe63fe608ea9dfcc3a4c12d60b6b0679837cc3fd60f1b1dc0891c4454129f98472821541e0e0a870bcd8396c58920bdb04584abe651320a4d1b6883d745a72081f0bef830fc1bba1fdd04728264c1c460e710444824ec1a760b3b079d822ec2f36085b052d8396c1ab60ee7060b85eec2ff60ba70ff38321c134e0ae7042a8dee460f20ad306098324c159a0b02983cc3d8c3fda0d33041c82c126f7309930711828bc53720c13056983d8c3fda0d33049483034118529b984c98224c19260c6307b18200c15a60b33115c8cae614620928915cc3d941d2608ed0bf687e7416be1fb305218330c19461feb040d833cc1de60d1b074d8fea455421792969cc2a241eba09931b2c89f642fda0a290ff6820a43f3a3c191aac8bc6414b60de7050b82b4c1112093b045d85e6c1ab60b27057382cf452220c9293eccf06418020993196c82d9c1ece08e70bcd8216c14b60b9b077385eec2ff60e2705a0829741ae2349904944cb6613260acd126c8224c1ec62b58926cc3d741c460e131aac82cf41ec60b27054985e6c154e0b0295acccc0414b60e2706f388b8414b9355987ae8264c18260e13056982cf41bce0a5b04534d9661eba09dd05ee8238c68b2089306098ec644f313459860082d9c1ece179b042d82e6c2ff60b4106b88fc624f330c0107ae8264c1526212106de89a6416820d71058282fec3ff6179b052d83b9c102e2fb0934cc264c17360c5b0bcd8296c2fce0de717d84d26617820b0507b188b8251333c191b0c4c26664e20846904cc280c1db93f19868c82c125e330f5d04538806416793b1987ae8264c3fda0ad307738379c2f360a5b05fd82d9c114e0b3d04718b3a25c330ee705694d86672d20e7119808296c4b421fed16f84f0661ce208891eb48b0841a7538198bcd8261a50330de718f482b4a40330c0107ae8316c1eb60a0705c38239c63420b410649827f412061f85061a83014144131e987138e5c243d30c1305694fba61d262809045183a643fd60cf31974c252c1a3621010bc94b3a618020a8907ae8264c3fda08290582834641b7a0b4107898316c18260a5b06f382b4a7ad30c0107ae83ba417d20e049cb4c30041eba1fff05aa83d54143e09df0fef828fc1bba1fdd1954489a63fda22e09e34c2a2413260ac904d48267412620ad305f6821427f530f650749831cc7b8127a986798366a7753089304c28341267530a8910f08264a7b53368106ba8296c148d25a9876883cc273530f07054383a1c2f360e5b06ad832ec17b60d271c404aaa6113a0ad29954c2394579217951e148d2a615120e6d1c948bf241c46093b059d83cec117622410bcd8296c1cb60d5b077389684134e) (ReplayFast.packedGroup 6 0x2bd49521c239413260c8707138379c10aa2861052e4e10e4a2a0b3e9421c22245e060f089021c25c419c53f83860082a24159217f10538828ec6d1a0b4091c1c3d74127608bb0bcd8356c164e0ae719be4c60e1eba0b9b04ad85e6c1ab60b6706538cdf255070b5d074983b7412d60d6b067983bcc3fd6091b075183ccc2fc53f0385788bbf25e070c010544837c443f93b03845d8d40c1ab6090305738324a5a070933060e4d40e1eba093b045d85e6c1ab60b27057382cf41a060c929301c3d741736095b0bcd8356c16ce0ca71c428324a48071fcd1b404e00e179a29d49401c239c4efa090306494fff61eca0ea50bdc4dff618020a8907738379c17ce179b052d8356c12760c5b06dd822241e1221fd85a083bc45dfb0a7105644dbf6151209930fe68c924751a24dd115682b4c1de2089d13ba4e3f612e20e6e947ec3cd4115930fd86f882d0241fb0b2d050e89df44742095c93bec3d74114e08e719bec2cf419260ebd04494b5f61d6a0b409abec3c746579257d86d082d0272fb08e505ae83a4c2f6a0f7312de83b7412d60d6b05b5833cc1de60df305d587fac18d60f1b04d18aef41d45207d858e83cb27f7b0e931dde85e4c7b7a09769ddecf0f41d252bbd84bb8f6f4587a17929edec3a4c2fa609d30616496f6517a09a3060d837cc12560e6d199e82cd412ea0ad504bb4aaf62f36093a995ecedd415120f1d1678837c41de22f3505644a2f61d262a3d1c9e83a8c3fd60cf304358346c6a7a1792999ec29dc2f9a3a8d1a868b6d26a7b09e3059a822b2727b0b5d074982b0c1afa097d0bc982c6c1de60c6b04564a8f610860c431dee829da787b0cb307964b0f619660f330796490f61e3617929c1eccd543fd5283d9a8683572607b08f304f9833cc1be61feb14f28268a77bb17cd12f64af7619120dc904e4838b27bbb09cd1a86825726bbb08f318ee827ca73bb204d1fd44a77613c608fc98eec33cc1be61feb078d8f3726dbb0e2b0495833cc1be60d1b060d8f3767f520ea2966ec2484110134dd84e6897b249bb2c811d8883c2251bb0ec306e18fd7241bb08a904244fd762f260b5d068d83c6c19e60df30ff582dac73c13d5d860083c241752093b04e88d08252bb0e9d052e4c5761dba0ac307514f97616ba0e9306e183b0c2f262f81076e4c97666aa0e2a912ec36843f193c5d87ae8ee741325345d854482d9c673a31e0942ec3d7413260a93044982bf410c609b304894ee763f46086304494ce76151208e705738296c1ab60e27045d825741d520f0890cec300415120f5d04c98f38414b6083b059d82dec14ce08e71eaa83c2411120cf1075482bc419520b7104ae87f04184e0a270bcd8216c1ef60afb0773833ec15a60e39066c898747c3b0893064983af419c5261d84c987f8c1d660c59073c48876679a17929e0ec244c11252c1d85448239411f60cfb0bcd8216c19760d3b044382b2478aa0f089df6c860411112bed854485f241452088906ae88e84167525ed98f68e7b61d8a08e494f6c2bd42f1931ed847283d74132634ed1b3687e8c10c60f7307368b20411260a5b04734d3b6151208e507ae828f41c7a0f7307368b20414b60c5b059d83c2411122bd5115683b6c17b6179b072d832ec124e2c5505644f9b657aa0f089736c32a41591366d8600823941eba3bcd15d6826041f020bdd041e83dcc1cda368119248296c455a083b05b88d554695237a495d6c2a2411ca0f5d1656837743fba0f7307368da0473523249052d8215416760f09055488ab472520ac89156c2a242f92220c9656c2a2411ca0f7307368da0473523249052d8215418b60b3b07848af5415520edb05ed85e6c1cb60cbb04938ce52525b0e6d15164c4b611ca0993171a8d9844b19362d860083cc47b2a3b309516c2a246d0232491aaa8296c15922295059d832ec1e12202d8bcd83b6c57a92fcd874e8359479e20e5c9de6c2394152a23cc99e6c210c134523cd9da685eb46d023d75052d820ec16763ccd060082a2411ca3249106687f241b020a2f049282dc2799b0c01047282604141e0f25049282dc4649120cd85448c9241e121fc91a268af52769b0c010544839b46d0239a91d468c92414b61fc9041d838ec167608e707848d1341e6208b1065482a841b8217f11626ccb2416e1344d84c982f6c66c20e5b04998cd42409b0f1b06f9827cc4a29378d85cd832ec54013b8d852a8395412e9338d8400832243fb20dd90ff083d624b1b08e5183a8215453f20a8707a88396c6219368d842d87e6a4d1b0ce304494ea361dce0be70bcd8356c1db60c2706dd8e202491b0c27049385e6c1cb60cbb05ed8a0d25e1b0c2706ae4dc362f2208b09386c3d941d26094b068d85e4c178617a505dc4d436124e210d072d82344621b0bdb079848436184e09270bcd8396c17b60f31045882b445891220d84148c75411612c0d990483a4a681b08b114c483b6c13e208d10bcd8236c47112ff58600836442f223c489dfaccba41d252bf586008c9246d020a5b1d40832041b8229889cfac2a241dce0de705f385e6c14b60d5b076d8316c1b760f311f6a8e80279eb0c89074982f141df124f584938257271eb2e7504ed8dd4410b617ed0bc88c2d26eeb0e61044049dd615923b7584ae882841975337587b283de41ab13d759f8a832744361357598f083c1a4aeb0a8904728a84415920e651bf08d9525ceb327506004d9d61d26094b068d8d75254eb0a43123a4c9d61e6208b107a88b5c258eb0d1b1f9883a8a48eb09a31c388376250eb08d116b84c1d611ca0e6506688215464aa0f3093dac32ec1b76179b06ad8309c17ce2db59de48264a6b6b0f6507498a4541ab2098b06c5833cc1de6094b068d8292c4baa179307128e792796b0ee1047082d02696b1feb04d1492d61bce38b59d0489682516b0e29042a4c2d62f760928905ac292c470209a2979ac300413261fad1f8a82d0414e2088916ca824ec44821fed0bcd822745c31313586da85e641ba20ba0971ac3b9c1bce0be70bcd8296c1ab60edb062d836ec5069))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee71bfe85e6c1be22edb849d83c226db70b2704538329c2f360a5b06ad824ec1d76095b14214936e175a0c7e9c6dc2a1470ca0b1a986dc2eb41ead20db98f282d727eb70bad07774bd6e175a0ebe9badc2eb41e3d275b85d6829fa76b70a5b1d404ad6e1cbe0bad07af48d6e10ee3d5b85d6825da5ab73e5b110d4d56e11ca3aa319cd8215414e23e6304444f96e11ca305b05388222416760a5b06438f44c10a93c5b85b1884841a65345b87ae8384c192609fd04224c16e139a339a902dcda841eb93f9b8435833cc1755379b840082d741c320a191ac04ce6e18020a89047283d7413262bed1d518a15410aa0b411f31822241e120e71041482a8413e20df112d08357414b60c270513825ec114e0a6706b385e6c10b60f7b057d8241c19f6251b04ee89df41b660912928dc3d7413260b3d18d083c645aaa0833069c87e4c11b2336306fe8f18a44370c010544823943ffe0aff04ff83b5c11ee0b4f054f83b7c6da236eb042a83c1c190e0a870bcd8296c1cb60b9b059d82f6c11120f09053885f2476d536eb860082a243ffe24330fd8829c41ce208290be4835bc56d628eb85938329c2f360d5b076d824ec12b6346a9db5cd72c16812b6b87ae8264c58162b8b0fc98ad2c13ba3e2b1f358324c1dfa386a9f35c300416ce08e7057385e6c14b60d5b05cd8376c1176346b85a08d1441c61386b87b283d7413261fff0481827f419fa0b3f04a28eaac2f360a7b047d82d9c1e3208930631820cc1a720b2f061287fa4100a335505654eaae1802099305cd8236c1ef60afb04fd8241c168209f91c9582e841c62336304ed8376c11b2085b052d839ec19f631a1078c820cc1a71392b860083d441542214305b24f8ae18020f5d07098284c2ffa1ffd06fe880ac16820b9b0fcd85e6c10b6093b051d8ad8a405739cb052d8376c160e0b651ae583c241276179b046d83d44174135cb9a85830024b972f4b07494e72e18020993059d825ec63420f09041982a841e320e31076d8276c2f36085b065d83dec15f60907067d8d58c1a7208d897a5c27cc6bba0df306e1890f256970f5d059e82d8c6e162c4b1090834cc4d3217e70ff38205c2f36085b052d832ec1cce0d3b1d4083c245e0609129625c300416ce0ae70bcd8356c17360e67045d82d041e120df104f88244a57173e8b19c5c3d7413260ad3128583b9c1bce09dd0bcd8296c10ce2d549f45c30041eba099306d98dc2c13ba2743052d8376c1c623693078482a8416820b9b0bcd8219c16ce268c9b85c30044efa238318c18296c1e120b4106ed8d42e15420e309285c300413260ad307738279c1bce179b042d8296c12760967062d8ea046ee6277c9605c3d7413261fff05268c5cc47e60b3f1109881cc1bb60db3052d89d0c13ba277c91f9c3d7413263ef304818edcc1b6617fd05698c2641ee93ef3860083d7413260b3d06818edcc1b660ad307738279c1bce179b042d8296c12760967062d8ea046ee70f09187e8244a76e70c011d818324c4c060f09067382d041b420e5b072383dd262e70c0107ae8264c3ffe1f93103982cfc656617e70ff385e6c10b60b9b07b382d044f263d33059e481ce18022213076d8376c2f360a5b05cd8241c158e1fc7073382cec75020b41078482d9411a20df106d082e74189a0823048989df265670c0107ae8dccc167a09031e9982d04173626030bcd85ff4108e0f749b99c340c4f2623d10673823d446670e5b07234f4ce18020f5d04da8240c1eea0847072385e6c1cb60ac70fe383cec19ce0f090649837c415420dfd05ce8313248670f5d04c987ffc1112093b069d82cec1e7608bb0bcd8216c14b60e5b06ad82e6c13f60907059383b9c16b617bb0bfd8376c1c8e0ae710698293444260b3f1d81836cc15a62793059e85ff415fa0f749069c264c3ffe2a9306b78da4c15a608e50fff8854c10ca0daf1ce08e10c72a70f5d1d8189e4c62092153860082a241eba099305b282ce45f260a2906198224c15260afd059e826f41b7a0a2105a0837441c612f93849483c445725279385b18340c15252b938bc883d943ffe0dbf05c882cbc184a1fe905218a9d43fb20f5919988312a6d2708e504c987ffc49252a9384728264c3ffe3f1307b182b4c4927096506d9836bc760639c11c214fc4e1a0a3ba906fc4dc4e1eba09930711824e418720e3311ca4f44e139a3e629689c268c17ea24b1040d4e44e16ba0e9304b58346c1b363a31076e4d84e103a09289309c293411620f3104688b12244271fff06a68dc341b7d3413865e8201413d60bf306e54c04e1de60e9a9009c32241d2635e3075187fac19e60f0b068d8366c109220230bc94d78e51ba0e9292f1c2a2411ca1fc907928222411b2093b0bcd83dea4dc70ac91016832ea55c70993065d836ec2f360d5b061382f9c12ba0d5d054e8ad8241c708e515918ea8c10aa3e6311568222256c717f107844cd8e180209f104d0831e416c93563860082e6c18760b4104f88df0c16c93e6384c9824ec167622410bcd8296c2f660ee71c5a4f18e18020a8907ae8264c11120f090538839c410520b4106ae8968413e20c27052d85e6c1c760a67047389df419760afb04838324c54460cfd1be187e4c16c93aa385448321c1d0e0a5b06ad82cec1a4e3bec9251c300456463ce1052d820ec16763d2304448d30c19020b709591c2a243f920e2916ca4f48e18020f5d04c98316c16760a67047389df416820889044982774146620429511c3d745846089304ee8338a58470a8913be88e0c14b6088904148a90a40470f650fd283474156537c38600822241e122f031fc18b70c15420c7896e1c3004134217f092e1c2a241d3a0acd04ae8309c1c4e179b052d82b1c1676084d065483c2245870ea3055989ea43fd534c3854482224140a089305b385e6c17360cbb196a82b224e870a67047389a325687088916a183c22468732d5073882b225a870a891f818ea024a870f7304724e50e4a2a0abe94a1c23941a4a3c1890a1c3c247de208449721c7fb4159a25a09321c296c18b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc105ed824c2779f3acf04c982734751a274f1eee8da046afa345d056982d8c14b60d67142e4bb3e11d61ff30bf989852759f09cd1b408ec44799d22cf864c82a12799f0a8904e68f7746de220cd074e89654159120cf8bca8fd3e6e9e3c0097a7c8d0c1511374f84e68e7d24e9f08e504c98273411f239f51a86835746d020ad306198dd12529f3b811f9889c32429f08e5047c8b13a5c9f08e504328ae9c10aa0f091d888321a449f0b5d1a2783b72589f09cd15fa4d13e100208e518c78278c143a091d1ac78366411020f411d408296c18f62f0f063282bc47ab9358f9847820024b1f08e9067483562531f0b3b15a14c63e1eca38b10bd28e23c4586306715414ea3e119a27b49547c2d741e16088b0679837cc3fd60b6b18ae4e23e158609e311614c23e11fa2b311dfa4fc3e4e0208549787c2a2413260ebb07138379c15923a09052e4f43e2f360b669687cc04c3fa5350f87b28309416ba3e0f0bfc4c43e1eca0f7917074f83e117a1ff89707c950c541d360f85448ed5c13253a0f96538f19a541f09cd1e074c83e15920cf105a04f03e481e09769607c26d41681340f9e9b8aada481f0f65047282d743ffe2b371d9b8bbdc18e63fa9058d83c6c1d8a0ef306f9831ac1cd60b6b076e839f4476e389707be881f25def17a1187b4dbde18020a8906a6829dc1dc208e113da82d0418b62b11052d887c4159130f785ae83a4c3ffe39ed155b821dc6f6e0edd04b5835ac16d60cf30779837cc17560a6b0ff5831ac1cd60f1b1c3b825341a9a22770fda8d81244ef0e930fff822b4165a08b3058e4e1de1d260ea304d18f6f460820f331fde4dede1cfa3db70679821ac166a23b7984b822b27b6f0bab053587fac1d261fff1f5b831d41a9a36049f5bc239472fa0ea3047c8270c116d2ab785448f0546fca2237044483c2414b60ebb07138968412ba0829075482b226e6f0b3d0fea82d02766f0b6904724acde16ba08dd079e894da7a6f0c0105708378416812537847285e8416d208e511ab85ed475ae31d707628915c586e3237852d888de114e08e71b0b4b0de1c4e25a104ae823b4143a082d134b82eac2f562cd7067983bcc14ee0a2b04358206c2f060b2d04518268c111a08b498ebc3d7419aa0dd51a2a829dc59ae0b3c9d6bc2394148e37e5052d83a5459012cd785448264c164e08a70bcd8296c184e0ebb06f38968412ba3b578bf682fb46b420ac891abc21dc13aa24571e2b8296c11ca0ec517cb8c6843f560c6305f9827ac64ae2e1518f64c95e18321f83065e4f15e59022b970fc18b85248af08e51fd48346c1d8a0cf305d58be5e105a0a2d04768318c4cc12b9787138968412ba08ed050e820b4175617ab067983bcc10d6081b0596821d41345269787ae82cf4682e345507ba83354126a082d1fcd82cb2712f0f35147e8c25e15c620fc904bcd05c1ee93f17862185f625e2f0d6307164dc5e167a1fd516be4ec5e1eca0e931d10828941c2a17a50bc98fd9418860cb904514c45e18023ce51f0bc338413c20b409b0bc3d74682e2803150bc2a4c1eea08f50bfe821f4167934179c4283d72482f080104308ddd2502f0f5d04c98384c18262fe7859e82d8c15a527e786448387c10ee0e57042448f9e3f9a39a89ef3c2a2411ca345d1e708296c18b6083b059d8359c11120f091ab3830041512099312518f59c1de232d5057883aa416e2095d06e08289c10b60e0711b387e4c1466205b048948d9e433a0aa49eb3c2a2455c60ac89ab3c21546aaa35749cb3c3d9418e609e5050a8fea44e4e0d1b05768224419e60a8b05e44899e198208809e33c5f3479c224dd19248dd444c8528679aaa8c78260cf0ea31f988e44a7f4f0b99047e4be9e18020f5d05a08368477b52ba785448239415e2086511984b69e18020a890564832ec1576179b042d85f6c14760b71064085fc2754f0e65074e8215414ba3ca796818264a594f0a8907b28312444f617e5040a83054740e292704e68e49a4e4f0c89074985e4c16360c9b077987fcc1d160c8b106e4e49e5646355a9493c3004151208e507ae87ffc15fe09ff076b823dc169e0a9f076f8fea41a360f1b0679837cc159609f31b83835bc770e1fb10538820a43f9217c91a23821544a2a0b3f16238bd1c1e12093b069d822ec6d26179b042d8356c67160b9b0ff382b9c78b60b41059e838841cfa205b1bcd8891a5e8f080106008264c7cd63c47076d8376c2f360a5b05cd832ec1cce3a81140182d045e060db307108244c1102205b050c8891e18c608049e23caac411612c47947583002688f0c0107838321c150e179b052d8396c17360b3b05ed8d1aa770f1fff0444824ec167608bb0bcd8296c1ab60b9b065d8241c164e0ddb064382b9c708617b51d818aac4151208e504c9822c4506a0c2907488215447e60db31ca982d926e0f08e50738834941112093b069d82cec1176179b042d8296c1ab609fb077385fec190e0ae7154982152740f08e504c987ffc149a20e315bd82cfc5df60e7106928222412760d3b059d822ec7606179b042d8296c1ab609fb077385fec190e0ae7042a836cc7e263efb87b182b4a5df73cfb0444824ec1676179b052d8376c4c253cfb8544829c410521fc90be4822c411ca0edb05ed85e6c1cb60b2705438c9ea56f70a8904728e8ec1db60ddb05ed85e6c14b60e5b059382cec150e08890538839c410521fc9193dcb02c10a9227b85448239413262d5b048a87f241c520d25079283294185225e30444824ec1a760b3b079d822ec2f36085b052d8396c1ab60b9b06bd82bec164e0ee705ad8319c1bb60e27072382b9c15a6233b060083d7476061fe3059e8340c1526087d063e82dd414422d7c999dc2f341161233b87b287ffc6fb609ff076b823dc169e0a9f076f82cbc167e0b79151d8e8ee149a2212951dc264c3ffe27db0ff183acc18263ac906d7829e410f20dd1062c4ff6e10fa09bd05494df6e153a0a5c93edcf8741eb93bdb87ba835d4137a0e3491edc322453620a5104244d76e1d2617931c588b1d253b7) (ReplayFast.packedGroup 6 0x2a1f0694823b42f42746184e6835744b42357d06138249c14b6179b072d838ec16760cbb05ed83c2456860931046885fc2af430e03072f87f3485417ba19bf297282b7430dad2ed0829b41cbd73a18736938841cbe0e033d409da02bb430e032da05b6867c2e0c00a6d0c3d941d260e151bd88b3428b4309ed0fe95e68610860ced06fa5a686196a0f1d04ae8309c2f36094705638a7b2bd43281904c95ba8677de3ce0a750c35a4ed433ce51a0755a8611ca37e51a4f8c45c19f2223706178296c543e08ed12d050a866fca31172e50c88dcd9430a5b2650c3aec4bfd74a1840082d7414b20b21044083b04118260a1074c9fc849c0160a187ac827646f897f2185ae83a642f863e81076e5dc863f9a23e726908900c6492249f1d468937419320a5b11568223c107608e716265b4863f9a34eca690c7f34649222ad3490594862f720eb916e08306416b1692185449b8841da20f31076d8d1342f36307519205b886121e4e218fe68927aec4308e50bd08905c4c2a0e6d06b483b14c8420cf9047c838bc1d5e0a4306518b704183220e5045c83562c8430801054482d74594e46c1052c82b0411020f21069082484c3820b5907178a4041d5e4dc1070c83b741cfa59c1047e82b8c4efa093f052d8376c1d762eff05645370611ca0af9053782214124a2e4f05775670616ba097d054282bbc55622bf4b0e0c290c3fd20c19065182be45b82088507578853c15dd46c1840082d741ab20b2107b083b04198208c12a6083b7416fa5f4106518290c1c5d54c1854483cf42f060cbd0ffa8318c11da31a1052d83aec1c4e295d056457d0611ca0999074c8f3d415de0eaf0bfc8d3545c9d5b41840083d9416ba17b50bd09a504102a0c151fd48346c19e6098b07159e504771a4280bca0c20044b1e0b5cb4a0c200415120f65047282d748f02428107b4823a419d20ae9078b834dc151e0d8f04a78333c1b9e0f7905b49fe04148a0de507228251454ea0f0f06878303c522a0f7307368cc04124a2ca7052d83aec190e3f0ebfc0c356417160df3060d8268c148629151a6e51e0610020f6505ae83a4c14aa0e5506aa825d41ef20e2b04958db7419e60df304358346c18367e8104d1566061eca1fff047b82d3c1dbe251507bc8a5fafd0308430bc9832cc1e660d2cbb40cb29c589e3ddd054e8e9baf5032d1f05cd8316c2f360a5b061383aec523d42819b6897202f9030de31fd35720610020c893f80832c415620eb104d885e24122e0937055b82edc16ee0ef70bfb8fdfafe030c8907498c974f2021783076a894541ac20961153f823cc13e617f306e285f1419e60df30ff98282c189608ab0595823ac41ca3bfebc80c2d74dc0225150bf987fcc11d60edd059a825d415aa0f1eb700ca5fc4a294e01867a886fc1db956018bcd8296c1cb60b9b059d82f6c4fa94a0186008273418ba0c27071385e6c14b60b9b056382cec168234510bc6510061d26241f040d83bcc19560aeb0ffa832f41ba60aed06318804c15c608929dffc25d416ba0d35059a833d44efe0edc9affcc9c41db525ff87138a47a73ff0a8904728264c3f8a0825042a4bbfe19120d290668821241c620871057683c4417912cff85c688284158d24ff84008322415620eb104d88fdfe1402098906c48f5fa4eff0c890bc18c60465420dc906484f5fe1cda310e96bfc94544b960b83181e4e5fe14c60cbc94bfcc0f410860e9304f98836c6bba0df30561890f254ff0b5d04ba8945441b60d7d1aee4d1fe10020c8907b287ffc12020d010bf087f8410220c11050887e241c2e0b1706cb8215c19ae0ed705eb830dc1ef23ebe90dfc5e0c17e93ebf847285e8459be0b69073683d9411ca3a3f0439827942fca3fa9068d82c6c19e60ef306258352c139a2d3f108a823e413b20a97052c83ae25a7f08e51b408296c18b60b3b076282a24647e0edb10668b29c50cd3a3f84728833c447d323f9f368c922447f09cd1cf68f77c53be3681165383d5c14b63c67062d82cec1aae20cd056a8a4b45a260a43064b4f77e1cae37e5111b8296c480629df8472823e4422a0a97136f8a53c6bb526df87b2838947e2e0c43105a48b7e11ca0ec5155b4b37e11ca0b6907368b67c7cbe235f04d18206c1de60a4b19af884547e9e2c5e99afc306417b1235f87b2821cc2fca3fa9162f8346c422a0cf3062585f627cbf17cd1e588355c65420ed504558b44c19e60d1b1fd44b17e40be3fa9068d833cc115639ed15cf4817e11ca09a3040d83bcc19560ec515cfc8e7c493e0e5691cfcca84741e0d5696cfc7e0c2f060c97108a8355c2f9a1f91045883b6c17b6179b072d83b9c124e3c011fb883572593f30db072b4d27e18da249f988b8df94646e2c80984fc2f6c6ea20e5b0bf68cd426e3f0d5d138fcd83c12b93b1f84a382b1c15ea084c918fc5e6c1e8e090c968fcf2d41801351f84d183a8c3f062dc0948fc2a24139a211f84ae82a741d3a3bef05644987e1926321f05494a87e14860df4990fc3d741326081305098bf9a683f0ad506fa4907e13460ea304218d78a603f1fcd04af4807e151208e504c9832941c5235709df7c92d413252bef84728264c73523a8d056987fb4194a0d5d042a8309c124e179b072d8241c17b625a905b24abbe149a0e4d062785fb42f2231d5199d493be111638ef86f9827cc482d30ef85b382b9c2f360d5b05cd832ec1176284295b7c37ec3ff60df904824f5be1e82088096b7c3c2c551e0cf30bc18d2d252df0993075d836ec14b60d5b18d082f9c7df53a6f84728ef3c112a3c6e9137cbd3c11113c6f860082a2411ca0f5d07118273411f22a2f15578d5f4159209dd065d82aec13763a8f0bcd8216c1cb6093b051d83b1c3f4e0b47078485fc414460af51d57c2a8444b92aaf860082a2411ca099304e6833e46afa2a2f0564832ec15760ebb06dd85e6c10b60a5b06ad85f6c12760a7b05fd8309c14760dfb05f383c241aba17f10569830cc19020b191f084a8be1d3a0ad116788890419e2088906008273412ba21b1049382d041cb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb40bac4c5e841cda0c01047291c241d2a0cf92538834341e120d9105a08368494015e89b644827141d1e081f06cf8217c8d1317a1047298a242f2a0895074a94a261cda7e70b144dd1c4be123c012e44c39b45b696c8992a19ec2299130a89077382f9c5ee2179b06ad83b6c1b766e50a444c309c124e50898bcd8396c17360bdb238457c261dce0be70bcd8356c1db60dbb25d851c26dba20c00bd84c23942f420e6d210482adc131e0a1f2904831844a2a08f30579827cc2fe60cf30779837cc3fe6098b067587fac12160d4b078d823ac7f520ec527d8823e419f20caf04178ec8418ea72093be88227ae413603105ae54826129a6c0905ae5082618020f5d36b89d022d813251516bf9e022e8130f5d22f8838f41dee7008bc04c5fcc6bba1ff307618dfe2e01308e505ae831844a2a08f30579827cc2fe60cf30779837cc3fe60e7f04c5833ac3fd6090b06a583c6c11d63fa93a6894ec411f20cf90bd7920c41e5d45f186008239416ba0f5d0711975c4f6e209e906f485f3c17ba083d2c889a78414b60ea7047389454160608f3057985fcc19e60ef30ff9833ac17d608eb20a8991441d8a092705498324c1cb60c63057182f6c97626571067c8243c141e3b21043a831d464ae0edd16e08bc82f6e3537129d8823941d2a7371acb88f172a6e308e529d8822541d2a7e70aeb8c24dcb0e16d7187aa823543fbe0a3f2938595c611ca08f92ca85e5c6cc220a88acb8c2d9c11ce179b052d82e6c1c4e2d1f3cf05f9c6151264e1322888d445a3e1791151782b228ce30c0107ae827047fb60a34a538c84847ea231a0a938d8d44151264513e0882b2415a20e9d0bc65d1c6184e09270bcd8396c17b66ad0ac38c200419120ab10758826c41dee17f70500826241b123c0ea7d8ce7fc8f620f0733d8cec045a3d47b19cff83c1c190e5601054352ec65e620a88b9d8cb47ca7630a8936b09c9447bba17ed076d83a7463c175b19a3f835341aad65b1860082a2411ca0f5d04c99c4c4e4a2350d1ba783b6c13b60bdb0bcd8216c1cb60b9b046d832ec1ef609070bc382b1c164e0c1705ad85eec19f60e07046387f9c150e61d13d9883974b7a20a9d074e82cf415a60ac9065285e44a46208090484829c4681a085505a08c4d416c97b318544823941eba09930bce82fb42fda69d1056982b2419b20d651a988ff4461aa0a09040482cf41b225831042a5c4c615122d1f07048302417360c5b0bcd8296c1db60bbb061383aec1bce4231056885f44159252318bf6963441251423185448239413260b310bc882b245f9a2d88b218c346c15d60c1b3be8560c67da236090552520c673820c753be8980c61dba2dc1074c8228c7c620ad919ba5df461d261f83192b8228c14c62030ade8c2a2413260e5d054e83a7415a60ac90bc89634489a16dd187988a1d4116175d18472823e46b6a0e0ea2e8c20c415a208d1190a5a746151208e504c985e74aca161d1860082a2415a208d1312882b24168217ed2c68824a410423231072e5ab461e6208b106c885e441802378d05445f3461eca09e5059185ee299a30d4d21405d346129a4410aa68c3dec15f67c50a268c8f441c860b0cac68c2a242fda1fc914845c34611ca17951e008d7fc16617f51878e90944196a2cfea7a8c2c9c70320e34aba8cfea471de0f1aa3a8c3934483d7b51865a85e32b6a30c6d104b5ad46682e60e0a5a8c2aa415917351b6d08d05cd22163518bc88a98286a3084d0bc6836d414456d518bc8824c29aa30f5d04c98388c19fa277d07598288ab2a308e5076887ee4166209150bc8895d282a30a8906ae89ed4e4216e518798822c416a22230ab28c5fb417da0ac90569839947fa235d11a985c94611620f313128c23445fe942518bd68a502f8a308d90fdc5714612760888b628c3a94459d4c51b42883d92e8a32bed04149d182c8a30dbb13da8356c17ce3c00b428c30943fd20804b828d93845a3d505185448264c1d760e271b20835b416da085cbbc8c3b4449a957918600823d41eea17d516be56e468b22248d173a9fc446899539186c6821442f820d74bec8c200419320d591ffe82b047b01559186ba8283412614591973a8e3d4455a3750b4c8da44459ae3416b8c8c36f4163151918679823cc482d419186009924414b60c5b059d8299c1ace08e7398883c2499220cbb055d85e6c10b60f47076397c4416820d91258853246568670e1048989f6ac9230a89075d8389c1aba17ed12e182b22e1230a5b075d8389c62814091875082d02fe2317ed06ae57c46755e0c00b788c2a24157608c7056499c462fda17c906865ec461512095d07548a152962317d504865cc461e1208890600837c45e060b41065d85f541b82231eaa88c296cb221651187138379c78022db4ac88c379c9c216911b9709938478020ee706f385e6c14b608470453983829c233c0131b05d84613465611b20883a4acc230b9b062d85e6c14b60c27075d8c502e4233e4104ae5484614b60a470bd0835d2f8230ac7076385e6c10b60c2704f38b6d2c8235ee11238510467cba35dcbc08d5b8411c9581185448239413260d6d05b682b5c1eee0d4f056f83dfc19fe09bf06e683b1410ba0c2733708389ad7c30c010544823941c82094106d882ec416920df70407839dc1b9a0ec51e0a82c22f3c30d5d0bf68d172d3c30afb077d85e6c10b60c27055d8279c6e3d5ee185ae83a8c13460ac3150255b861d8a76a0b370c5e6c14b60b9b1e9b92b82d5c30f39070a52b86148e2236b970c373459ae636132708296c148e60e0b670c239413260d73073982b4ac9c30c5b10d88296c1d760de71b0789682e1c308e50662889bac1c30c0107ae823d41eea0bd50bea8b03c1679576185448316c43620a5b074e83aecbd422e43056454d861c263084b1b0c3aec1c4e0de7138f89682dac309cd141e5358611da7460bab0dce84b74241611fd48346c19e608ab04e695a841cbe2b5b2ed050586191208e5067c830bc148657a104d18b44c3fd6081b07888224419e60ef30785832ac1092) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe930fff965e41e060883064182e4c1bae17d7057b827dc159e0b9f0bef82dfc17fe0aff05b483de4b6f23cc5047283dcc4a2a08f3067987faccaf20ca2a3bcd46443fd57b79bd409ec62b6f35579043985e8411ca0ec507368945476420a4d06a69ec64e7520bbeaabcce0f469e16579852683534dd920bbeacbcc23943ffe6399077f837fc1dae09d7047b833dc1e9e0a9f074f8277c1afe36d12b5c823e419f242b906d782cbc1dea39dd07b287ffc16c27879057282d14128a4de9063f5e1e61d2625150630823cc15e609f30bf98e70419e60ef306f987fcc129a0c7504c58312c19d61feb04858352c1e3608eb390487e0c1832325704518cdd4178608b90bc982f4c1bb179b984008322416ba0e931b3a8efd42f260b2906a882ae4114208a33e408a812ad7317a1235c59ae611822200a35cc239497b20ec50472825a4f9726ce135ec90ae63ffe5dd8be5cc7ffc4a2a08f304f985fcc19e60df30ff9833ac3fd60f1b04759d3447f525f3906df8353452fd5f39874987ffc199a5f09392883b6c13b60ddb362c85e6c10b60a5b05cd8236c19760f7b056387f1c164e17bb067d8231c3fce0b3b23ec980e410da0c7f391c836bc19b27c991ce082cbc18ea1f91049c830e41b0617e9045182f0ca0522dc0b91cc3004151208e507ae83b4460ea312d04b282b242f226a59040e82e74167a09290404829c44fa20b40b01cc2a241eca08e504c987ffc128a0e4506b7929641bdd47d9854483c24594e4b50b5ecc333499114bd9847287ffc1e2a0c95048a93764bbb30dbf06a6966029bb30a8907b28239413261fff356c825141c8a0d6f06f782c941a4a0ccd392897c241db60ad30bcd832ec10f60ac9056882bc4b8b16ad9866693224151208e507498264c3ffe0f0d392883b6c17b6179b072d832ec10f60d7b07bd82bec182e0a87063f8945411e609f30679837cc13160bab044583c6c92b20daf3e4c8e704165e0c75079282494114a0ac906b782b4c1a520b331aa085e4c10e20eed04b1838b292b308e504c987ffc1da2685905979534411b20899053c8356418461fe9056982c941add6a59840e9134294b30c65053282b2415a6179107388d84ab8b30d9d05d45b16611ca0edb05ed85e6c1cb60ee705439b38410a9685985448239413266ce1042a83c94114a0ac905698367418460ba90fd9839e4686a0b85130e5ae66151208e50534821a415916399847282da4139a7519368c9d6c499a20b5f043f829dc189e0b1f0bdf826fc1a3e0b571cf683d9411ca0f792b8c823e419f209af04978344c1e1a0f650ff883afcf93208150572825149bd17c99928a8318411e60af304f985fcc73820cf30779837cc3fe60c7504c5833ac3fd6090b06a583c6c11d63fa93be89c822ae3317a1047283dccf6330a8907368b29c49ba32491b408f79c14b60aa9062d89b8ada330e172668839daea330c01054483d941dea76c9052287f94102a0ae506f295724c0320e4104a0836c4176217b105a483d241bee080f07b28239413260e45065b83dcc1cda0b09049d82cec1176179b052d8356c100e0ee712d082b9c68b60bed10f488e0ac03369e904e285e5c156e098f050f85e8411ca0d1307b99cfa473fe0f07284482a1ae7d30f650472823e4195e094506a28227c9bd3251504b08318412b20e591ce082534dc5169e9854483d9411ca0f5d04c99f3a4147a0e3d046987f5ce5d20f7304a28391416de0bef07369c244660172e9847283dcc1cda7971168f5f3a611ca0f5d04c99a3a4127a0d3d05a9838dc1ee60e6d39b85a3a611ca0f7305448264ca6d20d6d05b682b5c1a9e0adf072e8309c2f360b9b07b28b47c128a0e4507368c022a6d31ff107b282514168a0e4537348235ca9520e6d2c888296c167653a904448e3f4c2d23a810777585a61eba0bdd041e941a4161d6e69860082a24c9520c4105208384412220b1104cb83a5c1cda7b4904728264c19f20925059883b6c13b60bdb0bcd8216c1cb60ee7046382a1cf4922508a834cd2a4111d606985ae83a4c18860ad904dc8352c16960ef306f9835ac163617eb076e8a7742f2573a9844a9f9c2a75308e1077083d7413260e23275482f74107a0b0f0447839b4b2220a5b07538239c16060a93064983d8c18260ad339e483b9a9d530c01047282d0417360c5b327085e6c14b60c09070482eec184e0de7389882c5410620c3129188b622a9530e6d21e4592a62f4209610630825641cb260a906778e5a418dd60a9bb9483a3c10de08ef07369544466017729af148945411e609f30bf9833cc1be61ff305058312c17561feb070d87e2c1e3608eb3a689b8a41eb27e2919c68310c13b256110fc182a4418ea0d6315ee5f8a66f8a366caf14c24dc49fd6e29874989454536208f30579827cc2fe60c75067983bcc1be61ff3068582eac14d60ceb0ff58386c12160d4b0fc583c6c11d6602905e18b704124650299cbf85e4ac0530c890fff8228c2f7209b906a882d641d1277d10621837b418e22f16b5e4c33cc97930a9b0fe95cf262f360c2720a858f26daa20ac8a1e4c30041eba0f55046a949c29b930c0105508e842ab9317e1070b82c5c1b2e0857066b82f5c186e08e507b982394dd92089529445bb26cb6264e139d85db26a59217e1070b82c5c1b2e0857066b82f5c186e4688a964c3004151250c93524836c417620b4907a4837dc101e0e6d32888296c167608e5076282c22a1930c01054483844122208c9066487f5c1c6e70d10bd09b92412617b49b2888296c170e08e73aa4824c4c6930edb05ed85e6c1cb60ee704938b6d2ea936149042d8289c5b6a0ee7233885e6c1e8e0da7253882432c29308c705d3929c48ce2090cb724c3b6c17b6179b072d83b9c124e5c88bd24c2fb41a860d0cb524c3d941ef20a8904c997a241ada0b6d07b68353c15be0f7f067f8950c1cba0c2705138389c124e179b042d8296c1cb60b9b046382e9c167608e705ed9d622cf1308e507ae8388c11f20cf921c4838341a1a17bd07a150e2618020e2306c887f4486a2) (ReplayFast.packedGroup 6 0x84b232a83264be6b3375379ac206459ba6520bb9ac20041eca0b5d20ea87fa4184a4dd51a8f948d4111e62d53c9a833cc1016098b06258cdd415320e993d1a83d82f26b080105ae823cc1e963cf52d1a83b2c13960ef306f98362c1c963375054c83a6411027a35b35c83b72b46b17f90fd8822245a8a2d94a91ac3d9416ba0ea5064c8cdd413160d8b05c5833cc1de60df307058252c1bd60d1b06cd8292c15d6082b06d583854e7aa17c304518fff413721f831138832341dba0de305595cf563ffe0f4d3cdc8290c9e0a08a307318b7029bab096b07b5823ac19e60bf30ff98262c15960ccb0bf98cdd419324654a0eac3d94161e32151e0c98b54111e0ea5064c94b5412d60cf304c58cdd410322dc4a96ad0b546a3d62d585789d15285ab0f650fff83a941932575522e883a7412ba2cf105138249c1ee2085b072d8af1415b60bdb0679824c41d560851077a83d32aeab0b5d0be191d4411460c4f0fc1964441dba0a5b059d83c241ee22bc5067983cd41316606919ba595561eca1feb040d8306c19e60ef306f9823cc1e960ecb05c5919541d4a0c9919ba820643fd230a4a32ac20041eca088f1e7a9d15415e24c550ff48309466ea17f9054c8899a98ab3f8505875d1561e123ef10bc25915611ca575123bc96654162a0895074a823e419f2090f0507962141eca17a1120b8398410c208f304f985fcc19e60df30ff98312c3f96088b078d823ac68623b17069482e941c2a0c25190a82c3ab32b08e52c8a834541e2a08c505628223c161e24ef1a1885e843ffe5f15304a8243cb10a0c99120b82184780a08f30579827cc2fe60f4d067983bcc1be61ff304c58352c3f160f1b04758cdd4d10a2e811bcd582561da21fb9146a83cc2be2b0f6523a88313cc9ca0a0f06128905c11e609f30bf9833cc1be61ff3062587f2c1d561f8b078d823ac1c2a491504d2836941eb23f64ac8ac5e84751a6014a48ac905c1cc20861047982bcc13e617f3067983bcc1be61ff3062587f2c1a96088b0fc583c6c11d63431064483d942f863c0504518abbc6ea20f311c0183144141e3b17062183a24174a3c3126d0580561d2609930fff83c34cdca5885120b8f01415e609f30bf983d341de60df30ff983bd41a961f8b078d823acd10a08a3066182f0cc24a1793050783b4c15a60a9d04ae8309c124e179b072d8ec7c17b60ad1045882e44675166e5854482394121e69213172825941892086515f758b9611ca23e7042a83b44ef220c23100f95396689a0f30b272ce00c3f2209db1110830e2d1cb0c893bb285e24176e0af705fb821dc3f9a0f6507bc961c2eecb0c0107ae91414ccca0b5507aa8c07c12be5211265054d96151208e505f0835d47b52084706238291c1c8e0e95067c85e6c10b60a5b072d832ec1dce0adb06ed8389c4b420f3b04ae8222410523c68b332ce7b4df494665860082a2413266d611eee83a74153a0ad30ff682b241976179b066d83b6c11620f311b1694e42f0cb0c0107ae82ad46e2d4865860083d74b6a23417055a83ad46e6e08f4b7d2c3d94c60a0f790bd083d94e64a0a730bf29ce94fa8a0e1eb9d2c2394964a65a521a2823e455627b18b6d2c23941d5e0e3f047c9bbe2cb4b0b393ea282a2411ca09931558932846afa2a2f3d8c8296c112a0cf9049f82cec3f0e08e73f38838bc11120f09071f87ec4e18a0f710564832ec157609bb06dd85e6c10b60e5b06ad8371c184e0ec70fd382d1c17ce0d5d04ae82bd46e920c1d050e93544186639672f888816c18a20bb50fc652c96fa8a0f3eb992c23948df20895047c833e49a4a5d05079f53496f38a0a4d22e290d14f742792587179328414b60b3b0fc38239ca449612587b2823cc13e617f31ae2833cc1be61ff3067282e9419720c4b044583c6c11d63f64a912c2a2413267e71044483c246afa2a2f071f9c31414860ac9065d82aec13760dbb0bcd8216c1cb60d5b06e38309c1d8e1fa705a382f9c1aba095d057a8dd24183a0a9d26a883b4c18663c6f2f888c6844d0a0f3d0fc68e2c418a23ee8a2e2dee841c3d79c5b4e2974141c3d69c5874997514868a3b213ea2838bc77f2351f1558932843fd6081b3f388a8bc14b60cf30779824fc1c7e0b3b0705834ac1bd60d1b06558290c11120cf538629431417862dc10bc983754f34170c5ba2882a22a18b0a89074982b241976179b06e38309c1aba095d047683074153a0df507698f1bc1baa179307828893a868b0eaf3ea2c7f34f7415d45ae8283abc1c5e3d211dfc85f0c7642351f0ff58206c18360cf30779837cc2f16094b07a582aac1bd60d1b0765832ac17167d9105778f3d4a48a5bf9071f5491610020f6505ae9a214cf0a0ec913f382e9412a217b9059083a6453620edd07a083304c90a3a811a87823b414b60a6f12d087eec1ce232b8b3c2c200419120b5d049f9d6141dba0c1906ea93a141ab20849059082bb4c90a29b0bac2c200418020e7d074c83cd466ea08fd056087fa415c60881053788e0c63060e211b4253a1610020a8907b2834a41c3a0ba504a882b24990a17b9065d8a6c414b2179b046082d9c88014c858400824841e420a8cb242c20041d8208c10ffa56216a3220eaab442c2d741d260a43042185e0c16b21793076e83a644ba94f0587b283a4c148608a305e18b7042f263257060c8389413ea1fd8b182c3d941c8a09453682574163f9a76a0b682c2734f50276a10577987e414dd4505861f832fc3f9a17a1116f5241611ca0e930fff85ed4f5f20da306c9820dc146e0bf70ffb82f3c18be0c3f047f85ffc13fe0b6920fc825e42f2a0895074a833e4658a08af0bd08945412c20c610479827cc19e60df3045587fac16560e6d2cfc88594a7f2094d0be18328c14861fbf2dfcc5f34d7f323512c888364476b553f9867a82734545e7e710fdf825fc1a9a0a43056a82fd4683e0f1126b0567e61eca0e4504a285fbc1ede61f9b6508cc0283f376f91e0085e846e9d6ef98be699384b72176f9847285e84cdf30ec5237cc2734f6317af987b28239416ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b042d8396c18760e6706338339c15260c93075696c7413e2581d05a08338c2faa0dc105de82434131a0930ad8ec30041eba761d0bf885ff41bfa0aa10fc68203412616d1d9a0b8240c164e0f270bcd8216c108e086705b38259c1802561d3b0e89f6c410a0b41075a82a84ab21761d87568244aac3b0c0104f882d042faa0dc12456835d2943b0c250ff4948d2a43b0a8904c99a6441ada0d5d06138389c2f360a5b05cd82c9c148e6b50ac0ec3d74108e0e470bcd8396c164e0ce7054994d8419256fed847283d7413261fff054183a0c130608d3066985f7410a60e53077f82da4fbdb08e5076292bb4180208e507b99c2b4ccda25c3052d82cec14ce0d67078482224e6226f1126488216c19760ec70bcd97c441e8e0b410bea8370412194aed854482e6c3f360c5b0bcd8216c14b6093b07a383b1c1d760f0904449c3b415920ea9065482132e1db67110544543b617362abd047283c24111258ad0bca9f6b2eedb6789244455db611ca0c5d0fca82172f6db0c270bcd82e6cdb414b6d85238391c14b60e5b06ed83cec9b920f08b6b6c3c74f6a14d6d85a699832eadb0e9307158e5241255456d87018387af2db3b2114bf969b2d2db0f6504f28e36c7f51516d860082a241b620888bf36c9d6c1e7d5e6dbb3692b82dcdb0c5b1a129d9b614b65050ab36d3a8411c9666d854483aece4d97a6da82896442b4db08cd04d75a9b6117e0dcd0bdf5c9b61c4e505118a0589b6151208e50738825c41592574d074e831947ab9646d8fe5830ac19e60bf304b58346c14367610a836c300411ea0f750410895f2bf5b2ecf19025beb63ffe24daa7d6ca76c6db630ef130f59eb61c065baca3d6cc884da197bad902d8f072b75b0dd7041b8d1fa975b710d128a5ceb611ca0ec5047283dcc8d597dad854482e6c18b6179b052d83b6c1d760f312686822c2b35b0a89049d82cec2f360a5b06ed83cc411624dc906548b1229d5b0c01047a83dd42f824090a356dc2b478b97aad85448af54455a0bdb05648396c1d5224f4a156d67345f4d7cad865d85e6c130e084706e38309c5f4e0d5d053883072b15b0b9b10509ec42915b0d8d04985c2b6151208e705738d17414b60d5b0713822ec77d9772d854483d9411ca09933c089183417a208f9067c9bf3410ee0e57049f83abc1c5e63053d26829cc2fca584d071f824b499422a2f052d82cec3f0e08e70784822241ee21fb1386282b2419760abb04dd836ec2f36085b072d8356c1b8e0c27076387e9c168e0be704ae8357415ea0a1d054e8dd24183a39671e379354418660c5104f889a143f196fcd86a69e534920977cd86009af341e1208892ee69673416816bcd849d83cec2f360e5b05938391c682e55f4aee6c300413260da10550833c4be22178d05d982e72b39b0c010544829c41b823e90a8e6d73341e1161cd87ae82e6c12b626030bcd8356c108e0ca71a0b823d41eea0bd50bfe82cf2959b093b079d85e6c1cb60b2707239ad42b99b0c01306682d041b226f4d04988222412760f3b0bcd8396c164e0e4713685833618020a890550833c4c7916f4d85448364414e23e90aba6c300415120b9b065d8c83ab69b235b39a68dd6c1c3d734db1a68c884197d634daf26955e44a8608e524a6829341a9a594d044a83a54f29b7e7117ad5653611ca0ec53d8c52536fc9a3ac930a65453677f2351eb0a6c9454e21a37c4bf26d9be411c95e4d847283cfc1ee67a4cbb26c5f0c1d461feb36468306af49b08e50762931341d5e08f9237c5493615120ebb064385f1c1c4e598d056453136167209cd04729ec64112a0cf93c925613610020c0107b29644446a20a5b15f68364410760b3b1d4082d041e1208890577838841ee20b7107528326417f22bc506798202c13160f61056083562eb1b0f732ac6c2b34d319658db62883d928b1b254305669e042b31b3aa704725a636a7ea5761052d8291c114e4864a0c6d54341d257e8d864483d941d260ce505d285e94109245a10bc95ea366e9e24031e008296caec20a47233258a3613463b810bc18210c6bb56c8d8679837cc12960b8b3ec859236100217c3344293214c90a0880a446c3d943fd20c2506ac9ab8448e97f0d84c582e2c19e60df30bc58252c12d60d1b060d9a2146a296b0d99ba830643fd2081918528b71419e62dc11ad85b4364a8645f4a686c5f245cd9750d8bcd8336aaa1b0f0b06458b5bc19e61ff30ff58326c4439710d8479827cc2fe6303d0679837cc3fe61feb078d823acac21660d94bf898528c1b0a8905cd8a1544362179b07548bb6aa41b0bb71e9b821da841b0a8907b283914128a088f05879e034901a5ff505645e03611ca0af1063285e12901b0a890472839c471920ac906328bc12bfeb08e506928f5a29feb0c8707138968412ba0a8904728264cdd423ce10bd98a2d2a7eb0a89075d8389c423d7df5860083d7416aa0f5506ba8257aabeb08f53c3283dd28beb0c0107ae82f44920a68e506a083ba413d20de905f4824dc1d1e0acf05e7826041f021f8f0fe69c3d4148a4af587b28239417c20e4504a28223c161e29431a2e9e3d4162a0895316a93152f1eb23e71d468c924659224dcb87ac3d9411ca0f79322a82f84dd6a23e712018ea3414b6083b071d87fec11ce59750487915d4c5ca3249126e824541cca0865076888ab42fe2257534d0515d611ca0d15304a565d611ca0b39076283d94649224dd115683dc416e20bf9213a9c1d41ad60f6b077982fcc2f960ccb057c8cb24111e0ea51878509d6151208e504c98283c799a0855160e8d554120a0a390564820cc52e22594b83ad76d4161e7fb519648223aff6b0f650fff83a9419322bc506798262c1d561feb19ba8d47c18322dc104518290caeaa0f4cbedac2c946f495db5840083d9413ca3fa9068d82c6c1e36089b3b90833cc1de60df305f98262c1a9609f3042597cd2dd6b080107b282394162a0895074a823e419f2090f050799554ee6a09e51fd48346c16360f1b044d833cc1de60df305f98262c15960d4b04f98232c16d6) (ReplayFast.packedGroup 6 0xb6d2bb65018e1eca087304f285f94102a0a151fd48346c16360f1b044d8326c19e60ef306f982fcc3fe6080b05458262c18960acb0455833ac3fd60d4b0be582fac13e608cb05b58212c1e560c8b047283d7413264623061e828f415060e8304c185f7410a60e5319029d48c149a17a1128a8ecdc117e0ec528769c2b469da08f90bd79c28cfbda17beb851c3bd44b867f5129919ec8c14b60b3b05338359c11120f093e5693242f6470a8906ed83aec12622bed056454c8e10020c01062882344f9a20b4105908f5baea4708e5128a822fc16d21fcd0bd0823941d8a34ed20c8823e419f217bf0bd783cbce9420a4306ac8f71419454623847283d74a846093d05b4823941d8a3c5d05b385e6c17362d1f39d687f347285542399028905c4a2a08e5130a8ecdc1d8a08e52ebe8225411f26fc304e691f0adf870c0107ae82d541eaa0d81201e51f0eb78617a13b9656f0eee7a0eaf0bd09d8848c1a584d071f50f0e18020f5d0fff835041dd209e905f48225c166e098f06a783d3c1d9e17cf04c083e0417ba0e6d04e6823941d8a08e507b982394d586097905b4975f2d58754c30fc78380c11ca0d6131cc82da4d0fa08f90487839d4759154c3847285ed4d9060ef53d368296c16761ffb05038239c16d208e5343e82c54112a17a1047283c34c8a24151061385e6c1dce420d21a1833e4141d43438fff9ba0c17a25943044993a0c15c60f4d078483dc4eb055943840083d9418c65043040182c4c3f0a088f0752832641e1208892021995541ee21fb13a218efe44c420d1b06798262c15960be306ac9314415823724ba21c3d943ffe0f4d0755833cc12d60d1b15e28fea494395043864982b8c80871fff0784822241ee21fb13ac183d34db06320504b5835ac19e60ef3056585f2c98a2658d058792034111d6d83b2aa8efe4850575838755826ac1b560cf30779837cc11e60f4b05e5825ac1d960b8b32c68c8148ca96e839892823929d070f65044982a4c120a0ae3040182c3c77f209450784995541ee24283a8a689884aa0655fcb641c2394189e5b3d05b49a1f4162a0895067c823e4141e090f052185e84e15a4af5328193284f0060a5b071d82cec140e0b87052383c241ee26c03044982a4c15c6080332aa88a84abfa09a32a81c3264d2d9650387b29328414b60e3b059d87fec140e0b87052383c2411120f710fd89e00cd806089305498241415c60803058783094effa3fa9058d83bccabfa5c038be599632d8070e35047a94d9416260cb50fc285fc2f0070a89062482b441d3a095d05138249c10b60e5b056d82f6c10a20930bbfec3a4c15260905040182c3ccaaa1fe904519375417862dc1291a9b7f4abfa1792b6fec398c68260dd50727557f61a360f1b0679837cc13160acb04f98232c8ca951fd852d8389c1bce2c2512d057bf618020a8904c98316c16762d1f044483c24fefa54fd0498832a415420b412ce6829c4197633a90bcd830cc5e1954fd85448264c13b60bdb042d8396c178e092706ae830cc10520c1cbfbec300457da0dc12ba69d43410a1577d85499b9b45a3e70acbdbec5fcc442a297eb5becf43c17354b7db67092b82e6fb1fff22ae82cfac6fb08e50762959b2fafb0e0323d6575f610020b5d2b3e969f418aa0a5504aa87e5c1b6e0b8f0ff78377c1eca0f7927108397c1c0640dd273ec357c1a9a7560ab3ec3da4191e0d8f27109ccf2b4fb747d042b949f294fb0d4d21e482d7aa4fb603d04af82b349fea0a5b052385e84fbe9747d86009f6f4162e098107c082734d0fb4ff5052d820ec1c760b3b047398ef417c20f09044482a2447ce3a8d115694cf416e232c90bf88d554195254e4b1dec7e3cbfba0e4ebedec27349fea7b79052d8200c18b62d1f3b5e516f62f6a58bd325e99eb4a37a235b3f9e546f62f420e033d8c8b29c81ba593d3cb689452ed7b4ff523068ea34e15a24dd19248296c19260a932cd69eab4455a08a710668a844b27a28171aaa89652c97b0dd7225ec380cfcda6d0cac5ec29341a9a4ff5052d8316c9e7a5f3d3f9ec380cda195f3d853a8b47cf6314f3db7648355aee7b17a12ac655cf63fa60df304cd51cf6b69a6d0cbd9ec3bd4bb395b3dafd6935b2d67b36db1a0b93eb2e67b77dd0bc754cf611ca1fcd12018dbf449ba3249052d82fc41de222ad041d9f6d416e1593da9268296c18b60b3b06b38239c11120f0904969d8f4139a20ccbb1ec300411ca2ba7311e8399419a20cf1362c82d041b820e30b11ec2a2411ca099305648b69c19760dbb0bcd8356c1e0e0be7042a8259415a67bad05b18a5bac07b5fdd046f500f612be301f29b257f761c060bad22fa53f76b69a45f4bbeec200411ca0b5d0fff83da411d20ce905748345c1e2e0d3705478363c129e0b4f04678333c139e0dcf07b98380c1eca36d12f6e820547f520d1b06798262cf2815edd9d9b83d9411ca39ed326e822541cda75d106f2839141e1e7cdd052683534fce2084ebe6eca45454ea084f0be6993845a3e6bf8b26eda374149a0d4d37648213ad1bb0e6d052782eb481ba5b410427503762f9a70511d0757d76149a0d4d062e826fc184e0a270bcd8216c17360ac70bd38231c174e2d1f3bb650d7617a26398beaedbfb42f7d5d5d84db8263c143e0b1f06e6831b4bb39455d85e89beb49209595d8fff9f1741b7d495d860083cc41162565d0468832ec1682179b06e097142ecbb0af53be65597618020a890798822c415a208d11424529762fe20d08b92ec3d74682e6ce1150b8980af8bb08e5322e9b384a8ba0995282e55176d73a405cb22ec3b9c1bce179b052d8211c18b608a735a85417611ca0ec5202ed873495c24acd052d8376c1d760cc728e659e761a06279307ba88ccc19cd6b9d847287e54132a4ae1052d83aecd7317d9d84ca979b2bb3b599d12a182394cb3a0995290e59676b0224ae1052d9e9b2b33b0c010544823941eba099306a48294c1aa60d6907b983b14c39a4ae125668296c1e12088906ed8331c138e0e2706ae82574da3a579104238311c1c8e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdad223954d2e2f6a77dcb1a5c252c12d67df2bea5c23941eba0f7306369a52c127a3c5d231982d9c76023d36b4a5d3fcceae5494bb0a585ed4a297435d39be5852e3ffe664b058b8215c19ae0ed73b25c2f5cac974673072b5992e18020a890fff9e02c878647f32e25825041e920cf706fb919cab8971fff32258277c3fbe0a3f27f95912e11ca0f5d04c987ffc94160c3d07418260c11a60cd30bee83bfc1ee60c6d0ff8823941ad20ec505f082b34faba5b3d3690943b4162a0895067c823e41e5e17af12e18290c1cfe080106009382cfc160bef2d4587fa41ab20b21334583d0416823a8104688296cf645668b8400822047a4a0f60ad45c200418020a8905b78cc0414b60ebb07139ec8ce1c20ac906ae8257411a2093b069d83cec1d9208290476828741b1a0b410bcd8216c1cb63c2907a0835ec100e17fb07238335418420859058283dd418c60b13062283dc4c2160ef30605831ac1036091b07b08228c1e420bc304e185f8c1959610b858585eac49497e0b87b2832641d4a6b0ca705c262c1b160b8b3f86833cc1de60df306ea990c2941708e504c987ffc88160b5306ff83dcc18da463307628f4dcd6fa3c5ca205ddfcca8e5780b847287ffc19620ab705bb823dc1dee17f7043b831b416d26d0ca7f9c31b4f4c577f38fff95fceeae60d7eb3f9de98ce02547f38fff82cfc12be08bf069f831dc157e43f2b1f9c7f5cbbe543f387369978afbe7210505ae577ce18021fff06208290413ae17d7051b947cc1b5a71f30bda90d72e3e70a6d04ab547ce83e6447304ab507ce1ac2490505d68235adde708e5052b87edc143e0adf051f83dcc16d2603cb579d73cc95e70a570fdb87f7c147e095f05369e98ab9e75f7306588245c156e0b77077b85fdc10ee0a6d2319823941ad2520d3079c316c14b60de72c3157dce15126e733b398264cb6e608d30feb955cc117d5b73854494dcc19927373a3398255aa6e77d73067f9d5cc1a7d7d73873695ecca1c64473055f5d5ce14da7012aab9c39b411ca0f5d04c995ecc88e60e8304c1835a42f420acd1cf69cecabce717a12e195b9ce15127a733b39c3d241bee6673863b919ce18da4472bd39d29cc12ae0e6d3e39529ce15120c6d3e39833243fae4472be39d5ecc9f664062b639c7ffc1e9e09df3c39551ce2f6a096d2239c5e848c657873b9be825b42f427072a439c2eb4113d7073b9be85ed4c0e71fff077f837fc1afe5c33059f53ece1efe0cff380955ece3ffe0e9f0bcf8297ceb255bb3844483c24148e506cb9d9c3d9411ca7b7d369085e5411f20cf9385685ebc1e5e0a4333598200c140632050549825ac18c60cf30ff582a6c154638b1071287f4c19da0e7eb359c3d94831a628d1dfc991b43fd6081b060d833cc1de60df30bc58252c1a560aab068d8292c19560e9b05c59cccc128a0e4505b782fbc66020a5b07138357412ba08ed0786833d44b862a1f3d91833541b1a3c28b999ddb8cbc66671305b7954cc19ea764d05f79878c66015533840083a4c17ea17f50760822041532092106ac9948477ea0dd33f46578ce10020f65077282f943fb20a59379a518ce13261fff2e1983d4c1c6e080f06ff823943f9a0b6939d6570ce3ffe0ecd341982714172e0eb7054f8ecdceb1a08e4b419c7ffcdfa60a370ffb8317c13fe08e507b998df2dfa71fff39e985f5c13ee0b9f057f823941ee6558d3ece82392e7a70f6530c983de418020a89047287ffcf4a608410708824441a220b1104648275c15020b81052482524b9a609950472833141e8a0d31076d8276c1bb6179b042d8296c18760ac70fed82cecdada0b71252e5734e11ca0d693269834c4e1a26348b269c34c4e1a20edb04ed8376c17b6179b042d8296c1cb60c3b0fed839ec19f617fb06c382f1c174e0b3b052382a1c124e088907848357412ba4953047282dc4a9fa3ca7042a8dc4cd2a6090507428adbad2a7719107ae5254e11ca0f5d047a83dd4155a0e3505b8953f4794e17f1053e821541d0a0904bd29c7ffc8b267253067b9324ae4a70c01054482394bb260b4907409814c1cee445304ca83654d7c1445392a192b8414b60e2706f38239416d22db4b029c23941dea0b69047283dcc11ca0ec525708df94f2260a5b0713825741e625ea106c699e74b6a24f5106ba5764ef67a75931d9b9ea32eb270ab705478307ce0254593847287ffc1c2e0d97076b9ecf416d27a8cb0c9c23943ffe097905ca85e541d2a5a930bf08385c1b2e558d076b56a4ebe261fff28499f24c1e2e0a8f2ac682d3af9271fff3a498275c99270e9f3d895d24e18020a89244983844122208c93c89824c291277013060f9a632a1271fff048b82adc556e08f6af89c2a243ffe0b49067b8f054a2d9671387b28251491197b13acae83bd411ca096907629b04cf22651130bca9acf495c20a5b075d8351c138e08273b2e5e44e1db60ddb0bcd8296c1dce4b7ca889c300411620f3123098391c96da0e5b05a083cec1b820888a309d3ab4682e0b27045385e6c14b6093b04c383aec111242ad07845b04e17360c5b04ad85e6c14b60d5b042382d9c1bce0ca7392e5c04e11ca65e3069f9d78c159a486306138389c124e179b052d8396c17360b27052382f6c16d208e507b992b84682e0e95045893ab41e6175e38fe69edb490c565e385448264ca1c60e49052990b8c123d71e386e38309ce1c561e3852d8389c12ba0d5d050e823b4c91976e38400832241eca08c1044882204109223db059082e94ca420d58a171c23941ee608e506b483b143f9a0be125709757414b60ef50be38389ce1c70c1d06ae5438e80c609cd1d9b9258c8b1a0e3f2c888296c167608e707b2823941ee60ec53ede822542f420f0907b89afe4db4a4fdd05778200c640a0e450649835ac15c60ef32e015258e1dea458d047283dcc1d8a5a7d067c9ea04e15a4fdd040195df4a3fa5efcbd31c300411ca0f5d0fff82d541eaa0a1f056f8277c1b02095f06b48c07c11ca403d05f085e547b5158639e0082b34aec1486385448264c1ada) (ReplayFast.packedGroup 6 0x7b287ffc99f60f69078b834dc191e0b4f06678373cc4754cfb864483d943ffe60fb065885e24122e0937047b83bdc2fee623ab07dc7ffce6f60e8f0ff78207c193e0a9f04cf8367c3f3e5f4b070f915b46eb6435cb9bddd1ec1b5a7d7b058b942eafaf71fff3cbd8315c13ae17d7051b831b484760956bcbdc7ffcbcf617b7067b827dc3fee0a6d063b8380c86b95e7b87b287ffca4f6467b06d1988ec13fd467b8fff839b415fe0edf211d825b4167d527b8fff83c0c17be17ff077f908ec18da08beba3dc23941eba09930fff998ecd1760c3d051e838f41e060e8304c18234c19a61fd706fb82f7c2ffe0eff06b48200418020f650472908ec117e1fcd05f09f5741ef2575b20318200c640a096b06b582dac11d60ec507b9833cc1de60df30ff9943b4e7666d21385682a6c1a96088b078d85fcc1a460f23047c82a4c2f5e0c6312e19fa34b1760a5b3d918314411a217b905a082a647add58bb859d96ecad17770bb06a7970eae17740bb285dc2e3c179e743aa05dc30043ffe7b3b04a085edc19ee09f70ffb908eccce57b3b8fff9b4ec15fe09ff076f8277c84761fff303982f84167d6d3b86009e4ec14820c572ef98380ce6e5793b87b2924ec107e623aa49dc3d941eba563b049e8368c17fe0f792bad8380c8ce60abeab1dcdb44d075663b87b287ffc2fc20e17058b83b5c17ae0c37311dc3de4d075423b87b283de499b55c3b87b283dfc1ef2543aba1dc2b3c8785543b8fff82b5c1eee0d7f067f9a0eedfb6094f066f82b7c16fe08ff2bad8380c91956fdbbbed8363cead577db847282d7487b60add041b8317c187e5f4b065f835a41cda7d7ca1edc2004cbb60d01042b8375caeb60e032b255976e11ca0b5d2f6d83374173e17df06b49fb6c2f6a0e6d225e5fb6eee960f3eaf6ddeb6c156e0c1f050f95d6c1c067f4b048f5eb6ee9b617b52e6d9336c10020b5d062a8295412aa58daae6dc20041e024cdb870195d6ae9b764db05db98e6ac9b758cb2fa58397c87e558db872f823941ee60e6d047282da411ca0ec53ede822549cfa17cd3f3855d6e8eb60bd135ad51d6e15120cc9078b98fcad6b70c01054483d943ffe579b040a8fea41a360f1b0679837cc131609f3332d8250419620f49070b834dc19ee0df704079d96c1b5a0c6d248291fcaecb725152f39831daccb7725b0bda9df74920a2c9f11ad89452e4b71fff2a2d83bfc1bfe0ed7047b82d3c13be440b059f5516ef282585b042b8335cec95585b87ae9816c147a0ef72539822fac0b74f9b2fcd831b48fe55f9bbe39828fccfe54f9b85db82ddcc735579b840087ffcbb360b0105db82ddc11ee0ef721cd98e6e8ce60876a1cdc5ed446b64904aecdc300415121fff30cd825041e920d37067b837dccce617b521ae82eb41aed619b87b2823941eba09930fff9086c187a0a3d04698334c17ae0ccf077f82da4a43608bf0fe698dac148a0ae506f2831b418020f65047283dcc1c8a094505f782dbc17c234ed3c558cc04a1da6f4b044a823e419f20d5d04ae8296c2f5e0f2f047683aec18f60a433870824ec1a760f3b074e85e6c10b60e5b3d91989b42ff60e4706288363411a20d7505a0833541e820c2105828318cb4360c19192b8b034ae7a0eeaad0dd1d2c99560cf325e48e2c2a43717b52a3590d7284370a8904728264c3ffe45eb06b682db41eda0cd704a782b7c1afe0c5304a982da4919617b521ae836b41ee60a5d06138389c124e179b052d8396c17360b3b05ed8e7b4139a08e52fae8b47c1e12088915ea92eb419f20d2ea2f5c7ffcfed6636b0522987ac1b1e756b05a7587ae11ca50eb05b499bac10ae564b0bda95724eb6166ebb87591fcca2960dad3779921cc11ca0f7336759ceb478ba67b105b35b3ae1eca08e522de835141c8a08953d40923acee5a7b6aa475dafe47eb570eb8bda9f52aa1d71fff04ef951cce6f97f6b852696eb4d6d66c730fe685f34b6d6514b3db5db8045eb55b6bb579838fad6d71fff05a794d2c3f9a178eb1b5c7ffccad6696b06c782d3c199e756ba9a5919cc2f1d656b8400838041b2e0bd730b55a5ae82d60bb7050f87f7cc2d70d132595505aedcd60dad06899252adcd7566b077b8344cfb95566b847283d7413261fff0689942ac92960c3d07418260c19a60853077f82da41ee6646b2a35c2eb41cfd646b845f823943fe20ec505f09b484faba50ed12e18225411f20cf9077a85ebc1e5e0a430544839fc9c167e0b05f79e2ac1aba095d0476936ac10520ac916c09c78a9b570c0107b2822241a760b3b079d8216c14b60e5b0bfd9ec8c1c8e0c510468836341aea0b4107a083084cd160a9906ac87fa418320b6f05828318c99562dc11c58825ac1c4a6bc8a655c3d9411463ee9040d838945a1d78ab86138389c2f360a5b065d8a63aa1576acb3ee59bcac1ed20b1727a55bcae3ffe4b2b06cb82a3c183e0e9f052f9252c90e663caa595c7ffc999608e505b4944ac18aa085706c7828fc929663cb07b9836b494fa4bad0517833e41d8a5a7ca895d38ac1b9e083f24a5836b42f4273aca715c2004b456090106809252cbe962c9ead15c200411ca0b5d3de5829541caa0f730736930ac88e60e5ea615c23942f6a502b06a68357cc9c2309f07628b47ce752495ca815c239456b609751b6e93f2c1d8a5d7ca7e5c239419f234c5061782f0cead97bcb847297d2ce67a0e6d07b99ea048e7963cbb3f9836b492957dcb84008322411ca1fff058083c0417120937055b82edc11ee17f724a582da41ee60dad3b6597d2c10ee36f727ee5db2ef59664e1166b9cd4446b57acb853b8f56cd5e56acb8fff82934b75a42cb04e6823da85975ccb07b493d2ab99709cd0fff9332e169e0edf04ef9cdf4929617b539a55632e3ffe4af304ef5232e19fe0d3f066b82ddc193e6b4abfa5c307ceae55f4b8bda919cade976a6d3eae53d2e171e43c2bba5c29b48c6660f31e9b51d2e100208f331a582202d6971fff07bb95fcae697)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = true) (b20 : f 20 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 87, 90, 113, 145, 153, 168, 207, 212, 249] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 41 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h41, h87, h90, h113, h145, h153, h168, h207, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b20 b43 b45 b56 b72 b76 b84 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7e307ff41ffa07fc1bfd83e301e3417fa1b8c0b8dc07183b1a03fd06c602c6c1318031a1e8d0efe06fef0746034686a3415180bfb04fe0146872341918111b802307c3403fa0f0c070d86c302c3406183a1be0d0c050d0f7e83bf02436010c1e0d070681830283701060e06830340818101b00060ffa83fd40fe837ebc17e80dfa1afd01fa0efac1be80bea09f500fa0f7ae0ef406f50d7a82bd00bd61cf40cf5027a047afc01e83eea0f7503ba0dbac15f805fa0b7501ba0ebae0d74057504ba873f079d60cfc04fd073a819d023f7869d029d404ea1c7400fd87df011d41efa077c1b7dc10e800ea0fb505be01bec0f68376a1d7c0bb5f01da06be815f412f802fb0f3e0eda836d40b68136b839f006d43d6a0eb406b586ad019f4156a1a7c0a7de02b41cb5065a812d022d600b41f35079a81cd06cd7059a019a874d41a680a6b049a009a878d038d7f031a051a808d43868186b021a041a800d43fa81fab81f506f5417aa027c1c7d80f5077541baa05d409d5e01d41ed5076a81b506b560ad402d50e6a833501357046a006a87d541ea80eab0daa01aa875503557c0aa818fa047d043e003ec3f783caa0e55032a07dee07bc1bbd0d2a8295009561c540c55022a82150015787e503e540f2a1b940b9580e5076541b2a05940995c03283d2a0e950d4a054ac0528177a03bc1dbdf836f012540b7a0894009587c503c540e2a1b140b15c3a280a2a011504de0f0ac1c280c2a08150ff207f2f03f20df280f943bc81bcb02f204f28079403781dcb86b902b9405ca1ce40ce5813907af43ec81ecbe07640ebd035e82d900d961abc0d6502b287990399703320d328299438c818cb02320432801943f481f4bc0f48374a03a50ed206d2c15780b4a09a500d20f52e0ea406a50d5282a900af602a41ca50e5e0652ff0252065e8229401483e4b03920d9282c9406483a4b834901494124a1e240e25818900894384a0c240425e082400250fe283f101f161bc40bc501e287710371702e204e2812f403881d8b0362056280b107317c1988098a08c500620fa2c0e88368a0b450ea206a2e054408bd005e87cf03cf6094401450f22839101917869101cf4367a0b3c033d829107114188a08440045c3f081f0a07850dc205c2c07083a7a0d3c1d85f836101614030a1e840e8586a102a14050a1c840485c11080a7a00850f82049ec02783c7a07050d820582f071e0182874141a080a0b04820082878140c08140b808107014180a0404080587fe03fe40c780ff3e1bf80bf9051e808f070f60c3c043d041e800f07f7706fc02fc83f7413f00fbb0dee00fc87be417b807bbc1df00df21ddd0d7c06eec0bb805f21cf9067c027ce08f800f90fbc83de01de61b78037906bc04eefe097801790f3c839e019e60c7801dd0f6e811e03b77043c003c87ee41f700f73036e0ddc80ee43b7035bbc1b7015ba02dd02dc04dcc03703d720eb9035c0d5ce0ab802b90e5c8737032e604b80cdd005c0f9cf83ce013740e721b3808dd874e034e401ba1f5c0f5dc0eb836ba0b5d01ae0eaec1ab80aba00390fec04aef07ec03ec805743cb81cbb032e0d2e86f6417b014bb80970276438ba01d81ed983b60317408b810bbf002e0fce83e740db00f3b056c016c86e7439b0173b83360136411b200d81f5983d600e7406b21d9c1d59e0d58055904ac8056036761e580e59032c869602967012c0e2c8116410b000b30fcc02ce83e602677c0f3037320b9901cc0eccc1b300b32019d04cc00cce1e980e99034c86a607a760c980e9d034e812606a77822602a740132029c1c9d83c601c64193a1b180b19c06303a320d19028c024ec1138123201181e19ff070c030c8286404303833060c020c800643fd01fd381fa06fa4013a1f1c0f1d81c706c7407d21de80de9e05e809e900f483ba01ba60b1c1ae9057480ba00c770e8e06748347409d00a3b0474007487da03da7c0ed036d20b6901b40eb4c1ad0123a011d0f0e070ee061c09690734819a069a602681c690634811a021a7801a028743f520fa807a986ea02ea407521da8021dc0b5003521ea907540354c3550395208a81c1df830701074103a001c1fed83fb01fb43e520f281bedc0e5016520bed01940e94c1a500a52092901f60094f0f140714818a414503bdb06f60114870a418500853820a000a43f920fc807c9817b06f2413d81793e03c801ed0ee483720172609c801c90f6483b201b270d640f7682b2405901ddb03760d768732415d805dbc39d8119200c90fa407a4c0e9019da1b490ea40276e0d48054904768252003b601481f6d0f240724fe06480f6d0d24829207126076c1b6d062482db0012701b607c481e243710171301c40eb6835b43b101b13c0b101312056d04b600c4c02d83d120e8903440d44e0a881c8906448122022261e6c0e6d03360d36f8022029b43e120f08070986c202c2406121d080d09c121002121e0907040304c141004121c0906040204f04040ff883fc404d80fe30df805f880fc41be00be3871b027c403e21ef00ef181bc06bc415e005e3f0e780678813c411e001e30fb807b881dc436e016e380dc075c41ae205700971831b005c43ce20e700671e1a700a710138811b071c60c70086d0036811c07eb707d603d6821c400e03f6307d80dd681ec06ec7c3b600b620bad04d800d8c07583d621dad075806d6e06b00ab10158872c032c600b005ad0f98826b006b783cc01cc43d5a0eac06ad86ab06cc4166203301d31c1a60155a013101560f18c39581c620cac04adfe06300a310118870c030c6043008310456802b000c70fe807e881f4437a017a301e80ee8837443e581e5bc0e580ba209d100e80f68c1da039a20cd102680468e00d01f5103a886d402d4603501d5102a80d96f8254005443ca20e50065186940294404a21c500c51c08a010a20b2d00280196c1f203a5a07910dc805c8f01c806c88164413201a5b02960496804b403203d2383a401a4435220a90029187240324409203c5bf0448004887c441e200e230d88058880c441a201c5b818b028b43c220e100611808b0284404221c100c11e1c2c0c2d0208810b020b6002c08110fe6800407f8707f003f086f8417c007c30ef006f083f301787c13c00f9a01e10f700de6c1dc00dc21ae1057005e6e03cc02e10e7087730338604e00dcd0470803807d8783d801734139a1b6001cd87b302d8406c21d600d61c0ac012c20ecd0f300366c1cc00cc21a600a61fc04c038c20c6104300030c3f401f4207a10d660dd0e0acc0ba101d083680168609a001a1016687a80733783a801a8435420aa002a1833307284194204a008a1c01403e420f2103900d90c1a400a4204cc08cdf0066049087d3402401c4303100510808843840184383d301d3408421fc00fc181f006d34169a034c1bc1e0bc003c10ee08370017061d4c09c100e087b003b0703600d6082b040580398306600260823000307e1f400f4103a086d002d0603401d4106a081500250700a00f20835341c800c830d2002a68290404803883c12981882044104200020c3f00029a1e4d07c00726e07801b8105c080e0076060d80058104c000c0f87a003a040d02064c1a4d82a000a0439020c800481c110001021f0103800d80c160006021d0106800280f04800080878041c00149b03000500808043800180380930713408020c4c044d82130013410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20a986008de841876083b0fa082e44116208bb0b5d82f6c1476166705938ee82725317db0fed85eea62531f31045887b4447e12e29856887d026c53083b0fa0498a6114209b89d14c22a4197632298fed87dea44531fe306e94f0a61b9209510f3d87cc470530bdb045d4a0a6193a0dac9814c3224116208bb065d82f6c3fb61e7b0b63837242d3a0b8c9ee4cc78419752dc98bf285b4c1b9608db06e9826942d4a09989f64c32243fca1ef90428822c411760cbb05ed87f6c3cf61f7b16248372271930c0106448d52417b608bb045887cc417221ed10568837243e820d7b061d820ea6a933a490644495263ffe1feb070d8216c5be20a5d0b364b9261c6a0af49b24c242c2f9609d89d24c79ec19f60dc91124c35743da20b689624c5a74115134498bad8222c185609d89424c22241b7209b905d482d425f130a5906dc4de262da60e0b0b858242c3e16095b14c48336c65e1358986e982a4c3de5398986d482a525313083d0fcd8256c3cc61ffd06694da26107a16d31c448798c3ffa1f2306698b2261ba6095b1244c242c3eb538898b6987e6c18b6090b0f8587d6c16b60dd305498334a561316d3070585c2c12161f0b0fcd8256c19b61e631884c334c4213177306e94f82611760cbb05ed87f6c17f6080719d04c82617260d6c9104c5f943eca16a3041e82ee42e561f2b048582c2c3f36095b068d8798c77e30ad30b3e85cf267e30b4d0f4648fc63f220dc89ef8c242c2e552df18f5182f3416c525f18b498374a73e3099306694a7c62da60d4b0fa58242c15161f9b04ad82b6c3cc632f1866982b4c15262cf18b598374a69e3083d0b698382c2e160c8b048587c2c15161f9b04ad8336c3e360ad30b9e859f417c635718f31895c62d460dd29cb8c2f8c1ba529718f8582c6a62e30c3d13908368c42612e71848587c2c12361f5b062d8d88264e30c3d04ba821842d061ecc9a38c30f42dfa20709c38c790c50e31643059f4c1c610260ad29038c27f41ae53fb18ff2830f41aaa23b105d187b3413060d7891d8c30043fca0c3d0f69831f475620cb31858831942e6a17d90fa082e8414f13ab1860085e8c3d9a0df30bd087db41ae934b1871183664117138b1847c85f9251631f0b05ad4c2c63da60a9d0f3982e325e630c3d069a82fd413ea35310f81831f24663331105ad4f4c61326173c9698c5f8c15a53531861e82fd413ea1f7d06a68263242631e8306f94f8c62ea60c2b044585d6a4c633c3106ad4e8c61216095a9518c256c6463090b05d5488c610b63c31858582faa58630c3d0f418320c119938318491835ca50630d35043a827d2406316bb1608828ec153a27d1859387f7277a30c011e6885a746f421fdd061d8249c164e083b053d87f6c14761f7b0b5d822a43ce21f410b70834c4134217089e68c3004191237510b70837843e82083b1bc8830ec1af60dc89ba8c322442a22a410bee85c241c4e0b2705ed828ec3cf616bb14a8c372418d20d3090a8c32243da6245106e4879ec16f60bdb071d8389c16ce2c518fee82a747a2124518644825a42cd20d311028c5c2415762f91861d829ea6f231ed306ed820ec17b60c3b07138259c52c237a09ac8c7a843e6125918ff287b4c3cf60b7b05ed838ec2f0e0e2705b3835543fba17dd054e8838279230c890ff2835a47ec20d55054e8291c3fba0e3b0b934bc461aba0b689b88c5cf44e2309c30bb14ec463da21f309588c20ac66231f0b062d48c4647020dc89e88c257419652d118f5f82144139d2511864487f943da60d7b04238349c12ce37a106e485f741ad20b5d06aa8f04612e60cb29608c32243da608bb0b5d82f6c14761e7b0b3382c9c1b920cb305ae85f7257c309e506594cf8618020c3d066a85b5414be169d0fee8d2843d1931e18fed85b1a43c30c890ff287b4c5ac21fdd0bee82a747ec20dc90f3d82dec17b60e3b0bc382d9c1aaa20e184f9832ca7ec30c890ff287b4c16ba0d690659835542cce0bdb0bc34b586191232610ff24958618760d269cb0cf984191129618bee82a7442c30b5d06594f98615760d7b069385cc41b9209690bee4c9861c4e0b270b9382f6c14760e3b0f3d85aec148e0dc90b98879a41aa937a186938259c77432a010fee4ae8617b60a0699d0c7f642e7123a18400822242fca1eb106c0827e41bf20ca105508244c12ca177d128085a641bb12aa186ea85c32654317e50b6989e04778217629a50cc8842d8d24a1863e87f6451430cb90f7e85ce241430b1b0f858336a5e4316671b90c2f6c1c4d272184ae8368c3d992b218559832ca6643083d0b698382c624235c09a90c20f42da60d4b19608c48612160b430ba18fc025c431f6504dc4d8864f023c209310c2594158a17849510c7f6c100d32218fed8249a44431fdb0f834f086107a16d3181085d0c57823f8106e94c0862fca083d0b698258c16c60b431de0c7fcc1ba52bc1841e85b4c2e8623409ee0c200416c238409ae0c5f94107a16d3070585c2c1916090b0f8582a2c3f360cdb0f8d8dd02658317e5041e85b4c1a96174b0fa58242c3e160a8b0fcd82c6c15b6374193c08374c3fe63f8105b188d061946173c9ea0c22243ffe0b1f0624495061aba0dc89ca0c5f743fba0d5d0b4e837227c830c890ff2833a415d20dc89d20c79ec1b912a41843d829ec17b60c3b0b338349c48832a010bee4e1062cc20d809420c22242da61f8906e94fe062fca1ff30f6185d8a4f0317e50bf985a8c16c5338185858216a47030bdb0f3d4f6062e7a0d810f8d82a2c1915398184e18343253030d290fee4c60612ce2a0115404fa061802083b053d87d0413e217089540c2aec1af60d271e40c22c43e620c890bee87f7412d2172906e44820617b60dda9f80c7e6c12c52f018bf285a94118a0a949d80c300410760a7b0b8487c2413e2350186b887d024a0317e50bbc87ae2520317e50fb285a8c2f713e0186bd8b8063e6236018f68837224c030dc9046887d0254031fe5180087b4a44030c01041d82c1c110e1f410bfc835c43e09300186058282c1965) (ReplayFast.packedGroup 6 0x3a65045d832ec2d760bdb0fed828ec17f609c70f938599c3ece0807041382c9c3fb20cb305ae82f74532a0d9d0ff88e3226b2b0dc50bf285b143cdd29959b4a8242414f60c3b055d8e9926d2b0c89061e831a4612a0bdd1d32832ec3fb6082706ce8d2c462e20c7c984ac2c9c147616bb1d324bc5658223a649b8ac30f417ea2de50fbe831f2662b0a5515008599c1ace0bdb051d821ec3ff617fb0f8487f6473c92e158b3485f726c2b1ed31d328364411760cbb0b5d82f6c3fb60a3b05fd8599c100e0b270fec8a80419721fdd0b398b04277cb17e50b6f85ffc1a7e080b1de24b796187a09f50f8182fd273cb286506004a7962eb60ad298f2c5bb43fbd21e5862c8296472d12ee586448599c16ce0bdb071d821ec2ef60b7b06e4831443ce208a9056e87c2261cb0c8906ed820ec17b60c3b043d8389c1af61f09104287f727acb0c89061e87b4c10c60bd304f982f742e52169d0b9c832e44ccb1efd06914e9961b2208b09532c7c245f2237a09132c21ec14f62a4105ed830ec2cce2e849432c2f04104217389032c7f943da61e7b04bd82f6c3fb61787071382e1c1aaa17dd04f982f924b4b0bc104844e69618020c890f698218c7c4a1f4106c8822c411760cbb05ed87f6c3cf60bfb15928201c1b4e0dc90fec82f4c2e720cb90f38836647d920d229592c32243da61e7b0b338f8e41b920cb30458879c43d3a3a289092cc8a411513e2586448376c10760bdb061d822ec1af608b10bc883722584b0c890f69820ec58d20c3b0f2e835ec12ce37a11be2c9a641b9127c595e08798a778b1f6104b089ae4478b08010fb0882e25b8b17e5040582e4c638939c58ff287be416ed31c586698256c12160cab05d5827e43f093ac58ff287be41bcd32c58bf2820f42da608e3067182ffc15de080b0b218371412ca08590ba98a8c46d093b45851585cac40d133458ff287be42c9d3d45844485f942da60c2505cf8202c152931458644820ec18760d7b04b3886141b913a458400829841ac20d809122cfbe44ff13c458fe1834e2588b0b6506e94d1162f860e389222c228c2e793845866d8aee2508b0e0b0b858322c12161f0b054587e6c19b61f1b15dc8dc42470b1f19071c4f6167a220bdc96c2c20041c163505059083602530b0e0b048585a2a430b1ed316348ba1670f237a09b42c20f42da60ce30b7187e12650b0c8906ed820ec17b60c3b043d835ec6f421f091042c34a41b913f05991887e125e0b1fe50b7c87be4149d3b058400836041a160b0b0fc587cac4b513505865582eac13f217849482c981410013105864583602420b1fe50b7c87cba5c0b1fe50b7c820ba4c0b0d1b0b8d87c6c1616088b054585eac15560c8b04fc8360411e217849002c36b42f5a1eb3064e4dfe61b86173c93fcc20f43f06397895fcc2004107a1e610bb08360444d20c8b0fc18310c63f30a8b10fcc7c6c2e793ef9854587c6a5df316d3048d82c6c12161f0b0fcd8336c4f0228e919504d3e6107a16d305a185d0c1ac530f98ff2835542f0e0c4705ed828ec7c7216bb04584cde616161feb0f364f5e6193a1fac96bcc24b42fbd35798b5a85cf24af3248906b54e5e61886173c94bcc30ec12cd31798b33832ca42f309710f84889e444420c7a933cc259c19660d271b744c9e64d3208a8913cc3004187a0c19048c87c1248f317dd1c3cc7a747a212879864487b4c1b92096905ae834c419660a9d0f284aee62fca16d30bf98ef027b7328e90f314b6e61b9216d10f98496e677d216ba9cdcc5b4c1ba617c310dcc5f8c4ed13eb998c08bae613ea36b9861d87d1a4d7337891cb44eae62f0e0c47052382f6c14760e3b0f3d85aec2e4e3c80945ccb1442fb930b98514831224173096106c04fce62f861762979cc7f943da61f3105b485aec16ba0a3b06598311c3f4a0d54929cc2d6c19a5393986ce82f7252731f09189ccbe4463012139970c87d027c730c0106448376c3cf63a398fa0826441b913239860085f6c3e0e1f410be082f043e0938398fac825d410c130398644835ec15f62f1106e44df6618020c89045d82aec17b60c3b06ed879ec14f61f4104c882f04753131d98600832243fca08b1045d832ec2d760bdb0fed828ec1bb61e7b067d8599c3ef60c47059387d0454022b5906e482b942de2224895acc32243fca1ed30f388c5643e521e9d1cacc35542dca0cb298acc7f943da608a905ee829947a21265985cc85cd41c412a59840985cf264b30c01064487f943da608b1045d832ec157616bb05ed87f6c18760a3b06ed879ec2cce1f7b053d8311c3e822a0106b8824242de20dc90bd283554115216e5134cc7a7419653a99848485bc41b9132998fe187f3413aa176311348316c3d6a1f0b05b582bd241332aa90bb14fc662efa089b064d8242c16161f5b042d8d5c2463320e9041e4f466143a1fde968cc22242fca1f690bb48312252330d5d0bee4c46618763b00908cc21ec17b60c86970cc32241bb6083b05ed830ec11763e00910cc2a7419653c19952085c2258330801131482ee24833083d0b6982d0c2e861e62900cc59341b9a17f497f4c204c2f5937e9851687c2c13d53be9851d82c9a57d3169d10184cfa61802166704b382f6c187608bb041d822c463d30b910fa0487a63fba2f2106594bba62d6625f09b74c25742fb926e9864487f943da60ae50b728372419660b7b071d82d9a71d30bdb0b334a3a62f860dd29874cce041a5520e998d485cf43cc62aa9048d49da62da60ad304ad8356c12160b0b0fad87b6c3f660dd29cb4c2004107a16d306c08382c69e2090b05a185d0c54d31f9b0f314c9a62d260cd29134c200466420d809634c376c10760bdb061d8389c12ce24409034c37644a013fa9856985df41ab60b0b064d4eea63ffe1f2d0b96830fa47531f311c148271a5b530d5d05ee4d6a616160aea92d4c7ae413721ea305a84c6a62da616a315e08baa641420dd29b54c5cac12362bc105dc4aaa612161f9a9954c20f41afa1e7d1654c2b4c695323310bb1492a619a60d0304ad8242c2d35)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce513be85bda5f871fe50f698820c12120c3b043d831ec11f6084704b382f6c3fb60d5506838279419ca0cb30bfc87a74647208a89561c7f94187a27fd0484821ec18f60a7b05ed87f6c18760d3b068387c9c3e0e084706aa833942ff21f050642837f418fa254384ba85d641ba2086098a1c32242fca1fe51c018aab47c063883061d820ec3f760a7b11c1833443e6208bb1d8182f6c158a1e7b067d8599c2dee0dc90672827c45e712383860085f9441061f4106b887c24183a0d0f06e28f9342ec62c8305f88c96417220d91070787f0c16ed2c838b7885bdc68922f0c9c41c322415760d7b16dc4820e1802083b053d87d041ae209089d81c32243fca27fd066887cc411760bdb0f3d833ec2cce0dc90f728bce27c070c890bf2833dc3d8a3f7d1afe8d6342f0e0ca911884b00e4a220c3b053d88ff270070c89150082d9c1c760b7b1c5e4bff62dee0ac513fec5dc413e23d4c95fec2c2c3f9609d891fec7c243f623a7d06874d7f63fca16d306878284c7c9a0ad305b18256c1ab6090b058582eac3eb61eab06e98381415e61773045287e141aaa0ce50b7b4fdf63fc6273d113e82b4a4efb178505d58adf674622f0c99bec25741be5237d95008f5f62cce096705b382f6c18760e3b045d820ec16f6387c973ec7ec412e20cf71d3ec284c54fb0ad30682889f61ab60b0b0f554b1f618020ba104d0835e270fb0c01064487cc411620cd10b688e8e26f7b1f771c4e82734417a2a010b338259c17b60c3b045d821ec10762abd050e8303c3f9a0e0f0f9882b4467d12abd8b8487c24457b0c010f98822c413420bc10fa04e2f61b920ca915568f332417b17e5149e832a42eca233c939ec5f943d8a1fe30b5283812467b0c8917b68242c2e562b6d1e1489402527b08890bf285b4c67ba0ced050e8303c1a1e0c2d05e68bdb41216178b06a585cac3eb60c491f8e896a450920dd3040a8305414c61f1d10dc4cf76111217e50b698f9747aba0c4905e48944418760a7b0b8487c242ee21fb1146e8374c7e3a172b04558242c3e1616ab0fd58ed7251bb17e50fad8236c12160b0b0b5585eac76bb235d0b7b8ec046e39235d931085f927abb16d305a587d2c16160a8b0f9582b6c7e3a0dd29f2ec9a7419ee3a5d04b88a4e274bb0c890bf287f944a220c3b041d829ec76023b4d0b8485bdc1b9217710562825943cf62065068785e1417b608a505d285f8c17560e2705bb8242c3fba17c30b6d82c743f65269d8bf287b143fc616a5070287aac16160d5b155682b4a713b2ead10368dbb42fa22b1c9f8ec5f942d462e209b8ec33dc3d8a0aa505024ac7611120c890bf2898741b920bc906248352c1696090b058585f2c3f161f2b1316498762fca16d30f3d835ec17b60c3b045d8bdb41216178b0b9587d6c4b520c1504b287d942dee0dd312f68f2b419ee3b0106768a9341a1d25ed8bb185f0c17860b77070787cb45ddb085104584dbb6191217e50bb2883b41b921e7b05ed822ec3e5a1f3104a887ae47eda172a9076cadb47edb090b17b6c5f2c76d9376d8b5d8efa43fb93b6d90a68276256db16d30f6985cac3eb6250104dc825442e4616a306e987cb415661f31045d85aec17b60a3b06638271c2cce0b270659825742d9a0bdd0b4e8203240db0c8915008599c12ce0b6705ed830ec1c7608bb041d82dec1b9225ad860087cb43e6208b10568826443e812ead8644832a41492332d1556c5bb41a1d32ad860785fb41a1d3cad8bf285b4c3f36085b048582c2c2f16172b0fad87aac4b5208150fb2888a41c09332d8bf28f3342fa2358d151682d8c3f360c5b048587c2c2f16172b0415898b64b520c1504ec4a8b618021fe50f6985c8c3da20d5d0f9687cc45c3208bb055d85aec17b60c3b051d8351c198e09c70b3387d9c14f60b270b6687b34769a0bdd040683074143a0a9d06598379462e2327505c0835d2799b2a010b338259c17b60c3b043d820ec5e9a3b4d1ac64bd36183a0a1d0b6e8c132769b0c010b8487c2415e235009ea6c5bdc5e1a0b93151883112729b2f0d05c98fc1412b5214d86e285f927c9b0c5b15268d9363e161693129c4e9363ffa173c9526c5b4c3f360c5b048587c2c3eb60b5b16988374a509b3b0d0fcd4c1363fca0bf30505836543f2a0a550f2a8302c15ba08dd19864f6363f363df106dc4d636100208890bf2820f417d20819046b827dc19ee0d0f0f628284c15a6095b06ad8242c16160d4b0f558312418e20d049046c256c5ce20b5a9786c5f94158a0b9306694ec3612160e0b1ee04cc3618020c890f698bdd479ea08c11506832cc2cce0bdb045d821ec3e6208b1063489692541b17e5061e87b4c3e8608c3066182b0c18ae17b70b478227c11be1eff06ff85efc1c7e0a431d7a82b3c3ef22ef5065f8ca642e5e16d118fac7cc412f23ef595d0822ea5deb0b9106c68f72411613af59d3283644197622f59510832e279eb0c3d1c7a82ef42f7a2a749c7ac7b4c1966166705ed822ec76212f75861e87b4c3f7a087d0fb187b8c13c60d3304ab829dc171e1e9f0b6f85bfc3d7a17ff069f821fc14863075153ac7b4464eb0c010f98822ec17b60ddb067d87d0415e20b68983ac30042fca0b810460823e410c63f350f678ead4115e32990b5f82e44116208bb05ed8351c138e0ba706ba87e8c3da21ecc9d5ac5b443e6208bb05ed833ec13f60bfb050382da42fb216f1066c829e27e6b17e51d32822ec19760bdb0fed833ec17f608070f838a8d42da20b690b7885bbc158a0b9306698d8d612b6263584858382c47892a358bf2822bc3fb239e50642859bc3d8a3be49c1ac7f9443aa29d51b0a831945e292fd5864487f944a220c3b053d85c242cd20a6916eac5f741aaa1727071d8291a53ab1fe50fca8cc5243ab3ad515008599c17b608bb1d324eb5662aa22d4956ac311c147616ba916ac7f9474ca08bb065d82aec2d760bdb0fed830ec14760bfb0403829ec188e1fd91cf28d5543d2a0c091aa44d55619121fe504848a55614d20d5498aac7f94172a1695063287b4c1b22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc30f79837646d522c190bd482d427c770ad3113e824126c7716d30fff8304c15a6095b05ad8242c3e161f5b04f58316c1ba627810b51828b413861e629bedc2c9c47b60a3b05688cf6e2d761f3091edc389c164e0bdb051d85aec3e6208b10f688f8e243b708010bf285b4c14260ad304ad8356c12160b0b0705828ac2e560cab0fad87aac1bf20e05139e83414102a0ca506e9829c41bb216a317cd4f56e1a52376d04584d56e16b61f0b0b65831ac4235315b9f8c85b4a42b708b118ec822ec13e20ad105ed834ec7071325b85ed87f1c1c4e3938962dc7c9c17b60aa6922dc300417221f91109c4c16e2fca1ec506694fe6e7462091a97cdcb0641b01379b86448599c12ce0b6705ed830ec1c7608bb041d82dec73371f3112d68d802633709d10ff287b4c6e361f310b2e822ec2d760bdb051d8271c2cce1f67059387b3454020cb30bee82db413ca0df29b8dc7f943da609d10f98822ec17b60c670b3387d9c12a62a0106598279466f9211b844485b4c3ffe0a2504c485e2411d23d44990dc22242da60e2506fc4b06e111217e50fff829743d521fa9054a4806e3fc60b049ff5c5f8c2f592feb844485f94155239889df5c7ffc121a0c9c99f5c5b4c3ffe0dd30b598ccac2cda1e6304268297263d70b270bee487ae64560cbb101887f6c2d3a1f9110a94abae5e021e851fbe48bae107a16d3048d87d6c575524eb8bb08360271d716d30be5830ac1216088b048d87d6c2eb6296a9db5c20f43eb60cdb048587c2c12b60b1b0569896ac19a5296b99d58374a62d717dd1b90879ea7cd717e5047c827626cd716d30be5830ac1216088b0fad85d6c15a627ab0669491ae107a16d30b5982f8c749a1e629fd5c7b4c2cce1f671d6549eae3fc63de29dd5c5aec5f952bab9cb885cf26757083d05698334c18260a930b9e496ae18260d930b9e4a6ae3d3a0d7298d5c5b4c3f36095b05698334c1bc6177306b985b0c3cc522ab858385a1c17f20b449a55c32cc1bca0d549c55c5b4c1a961f4b048582a2c3f36095b056d8c42416c52b2b95fe834aa66572a4b0b6948cae2da60bb304d98b2a26a5716d3047982bcc52570cd3119882d8a425725410bee4f8ae19121fe512c8837243dca3c9116ea4c8ae78560c009115c2d6c15a53c2b8f98822c419a231e89215c7d6c70572aa905b14a0ae2ec630e9071c480ae15061fa29fe5c2b4463d12fcb860087cc474ca0cd10fa04af2e3fca1ee50b688355455aa1f309ae5c5b4c1a961f4b048582a2c12b60adb1765c2b4c19a617e312f84eb2e1be60cb29565c79ec16f60bdb071d8389c16ce24cb945c87b4a719717e50ff285b4c6516264b1c588fb4c139a260b1ce285be43eee09d90be587f2c12160b0b0b9587d6c1a563f1d06e9826946889264b9c588b12c7da52a4b8fcd8256c2ec616b305694b12e18020c8904e6837842dc21f4106ed820ec17b60c3b0713835ec12ce0dc915008a4643fca1ed3050e82024181e1fcd0707835743da20bdd181c82a741bca0cb29945c300419121fe505248e82c3f2a1e5515008599c12ce0bdb061d821ec1076230b1585c37842dc21f409185c30042fca3da30b6e8343c43c609091a5187d045dca0b770fbc8982e75c637bc9d05cfdcc16f22af31f6985f943fca16d304e68dbcc143a0c0f061682f34738a2f6d0b7c8242c3eee178b0b9587d6c13b23f1d14248374c3f960a6304d282c2c1a560e389b79c7b4c650a22651ed14abce18023ed304e6837842dc21f4118a282874141235730607483ce3f3617629fb9c5f947b661f770bbc8def468e60a1d05048303c7da635738600827341bc216e10fe687d041c1e0ddb041d87e442d3a0bdb061d85dec1c4e096718ac4d1ce18021ed31f69827341bc216e10fa0820ec74662c69061d827cc6767096711d9c9a646f413db399198e2cc2fca1fe506878978c43c60909053d830ec108e0d550bd28219419ee0b771fbe87de46bfa09cd1d714e2ce180238b1149982874181e3ed304e6837842dc21fcd0fa08383c1bb609d10fc882f6c117617309499cfb4c180209cd06f085b843e8225e31d19c32244fa61fe49919c300419121fe50bb88d28c7ea608091c588fb4c139a35d306f087d044fa70ddb041d82f6c187617871bd087ca41aa935d38ff28799419ca16f70bc28d92417553ed384ec8bb4e2da617cb0415830ac12161f0b044587d6c18b6175b05b18e34e2ec60ad3066985dcc59e13f539f2987fc44bc62b530f968eb8a56a717e50ff287de416ee08650bc88355461f21f87066e8849242a71f7b04544f94e5326265304e68de8a4ca717e50ff28d14c3ef20b7704328978c1aa93453864487f942da61ed31b89833dc7efa269306aa824a414ca1f09043d82f6c2cce0cb305b98374c6c921f5a94c9c5e1c108e0bdb061d8376c14f63da29349c7f942da61e65067285bdc77c61785048585eac3f36095b058582d8c19a608db10844dc4e3fca1ed304b885e943e12087b063d829ec17b61fdb061d8599c2ece084706aa8984c13ca2b209309c7f943da60d550f328279419ca0cb30b7b87a7477c6090b0fcd8256c2ec60ad30b618378c1ae53be38b6982eac3eb61f851ef1c7a4c1ba52de386958ce042ec525e38ff28799419ca394d0b7b4878e2fca1fb104b8833dc3d8a3a7c9d71c322471462aad1bd18287446fa0c0f068787f341c1e09d10f98822ec197616bb05ed87f6c14760ddb0f3d833ec17f60a0706a38271c3e4e16670fb387dec2d8e0c4705938d18c1b92214d0fc885a745cfa31589a31c7f9419521ee506ae8d6345e72327505c88fec26f473ba31c018a68a77470c8905248ca1462723da3860085c243e1234a30f3887d0253470c010bf2894441876083b053d85c243e1234a30fa0835c419ee1ec516014d28e2fca09f117fe4e28e1912314305248aab446fa17e51511833dc3d8a36229591c30043da60c1d161287d043ce21f091532821ec54821e9d05ed8797462f1362386878284c68920ad29511c7f9412e217a510a68ab0c5f861771187c87f943cca) (ReplayFast.packedGroup 6 0xd029c97c242c3e161f9b066d8c8ba7c5f0d6b05b58242c3e161f5b062d8c8be57720b629117c34841b013c2f8be182f0c685f258f11fb490be19462e8f06574a0be100217e5041e8202c699e0a3d16678ab3c10061ffd06698356c16b6175b058587c2c11161e6b062d85dac2ec60af505e187b041c692acf85b18cb3e18b61f0b05ad8e7c2599f388912934d33e107a16d31b278f53c13a6274f1fa7c5cf474f6382b048d49d3e107a334f0b3e8aeea669f17631b268316a7a9f083d0b698374c6656090b048d88bac2e7a0ad311988fe026c9f083d0fad8336c12161f0b0fcd8256c16363bf10bb14913e55022f910b844a13e107a16d3040187c8c15ea257906e949e3e59e20b529dc7c20f42da61ec30b3e8374c2d260b529ac7c96e43e61258f855687afa731f08a305518da3a631f1f9d06244863e13260d029f47c7ff412d92e8f8f968d91a6d1f2f0f06e949a3e2e7a1f2306e94aa3e12b60b5b048587c2c12361f5b062d8943c16c5288f861e87b4c11860ac30f3c4bc3e107a1f5b066d8242c3e161f9b058d8dc427a1f0ac506694b43e2e7a1f2305b14943e107a16d305518228c1ba63f810b9e4b83e4c6a0d6a9b07c5e841599260f866c835e2741f2ba706e94a83e19121fe50ffd8201c17b61fdb0f3d831ec3f0e0dc914aa85c227fef29810f844bfde19120e290b9487c243fba2561053d48fde3fca3ab7052a87a54172a0dff064487f943da60c4f04e782f7c2ffe17c50fe2899dc149217910458822ec197616bb05ed87f6c14760bfb06638271c3e4e0c670b3387dec100e0b2715db830741c123ec90454820342eba1e9d19db8b0c412a526779e3b830245c3236e71c148d52278ef0c891540830ec10760dbb053d8c6dc18021f311d3287d0416e209a106844aede48f21fdc99dbc30f43da60cb304ae8feac1b4617a312504a6de101a0ccc98dbc22ec2d760bdb051d879ec164e212a9d5bc37fc2ffe22b6995bcb8541b9122b79a5b831fa796f20b7149c4b2de18d20dc89a5bca59c189e30b69c5bc25d417460acc985bc2f7c5e6d20b78644838a47ab52f3784e7830041912263715008599c12ce0b6705ed830ec1c7608bb041d82dec3e6208b11d3285e444c0126378600832243fca1ed310cb82924179217911f12822c411760cbb0b5d82f6c3fb60a3b069d82fec1b0e0cc704e387c9c2cce1f7b040385b1c1b4e0c470593835544b2e0bd3055987a7417ba08a90fee82e743fe209710f3887d0412ee0b9f05ff827fc2eae387105688ee5c2d720ce50f778955c3d7e1fcd172b4955e187a0c0d049182e3465f60bfd055c4b95e3d7e080d04ea8f15c196a0861063c82b3278af08890b6982bd41ad6090b06a585fac3eb60c4906e987dc410a60d6c9dcbc30f43fb20be50b9c832e442b61efd063e4965e3da63117065987f647ac921978600832243fca1ed3140b8d85c3e6208b11d3282144762e0cb3184b835547a4e1786984bc32243da61e6904f98372464b61e7a9d8bc32243fca166705b382f6c1c76178705bd835543cd20dc8988bc7f943da63d7d15f08a09a6c2f0c890ff287b4c117616bb05ed828ec3cf6166706238d2ac1b9128178644830f43da6086305e98ab9c5c3236e7045d82f6c3cf60cc704e382e9c1b92080d15e5835743da216cd1015833326dcf0c010f988e9945c512ae786068d39a65cf1e7b0b848f39e17b608bb115e4d39e19121fe50f6987afc5a2208b116b08de6c117616bb05ed828ec3cf60c4706e4835546acf0d5d06f28886417b929678ff287e542d2a0c4f04e782f7c18ca0865064487b4c774e08b1045d82f6c3cf6166706e4832cc16ba27a70f688e0d464e927a78b5c8d91a774f08511a534ae9e1786176299d3c30043fca08410bbb82194174a0b71149c4a69e191229390b84824a4457a36a78f6985aec58220a3b04b989f42454f0cdb0f8585c2c478934a7864487b4c6f3637db06598257417ba0d9d0fe38209c17b61fdb0f3d832ec5c013d2785ed8b49e1bb61e7b13004949e74f60b629c93c5f94107a16d304718338c17fe08d304058d2a2744f17e504058a9342ec522279aca85f92784f0801044482ce41c720c1105ec4a09e3fca2bcb06aa8c3e4188e0cd1051d8cf6a778f0e2710408b61a678f0afd044248f1e19121fdd0bee87ca416ba3cc69ce3c3224153a1fdd071382c9c17b60a3b0f3d85aec3e6208b10b6888fc2798f354706e44b31e2cce0b6705ed838ec11760e2705bd8f2027e8f083d04ad82d6c12161f0b048d8316c2ec60b6304e1891126a8f1e7b0b3282f6c3d0d2947841e8fa1c428f083d042185e0c2e7936478600830f43da609d10f98822ec2d760bdb051d8281c198e09c70b3387d9c188e0b27150089a1a4f0f1ed318fd8de6c6fb62a011ec24f61e1792240696c3c389c164e0bdb051d879ec2d76387c90c3c389c3fb93e8785698334c18263d309343c32cc650e16d511034ca1e19121fe50f69832cc12ba09e50bd18881c17ba3fab06aa835e462e231fb18cd82034128a1f291c644f41e646208449683ce9ec480e090b0fcd8256c3cc60ad30b618378c580d36078f75827ac12161f0b05ad886ea440f095d0bd185b32580f1fe505328a6aa480f08890bf2820f42da61ed306a58246c3eb609db062485cf41ba608e505b982a4c3de60cb305ce87a7417b931fb8600830f414320e19047b827443e623ef50f3c4cbee3da6379b1500832cc7ef61f3104588274415a2245b07174fdee191208bb065d82f6c3fb61e7b0fd385d9c1b921e9d0449835ca4af7178d05164e5ee1576388318bdc7e441161217b8444828e4160a0a710fe485a4274f7083d0b69881ec1ba61f5b066d8242c3e16095b058d8e93419a5207b841e85b4c3e4617730b9e8fe6c19a52bbb9b1a82b4a6777089906c048eee2e3a1fb29eddc5f942da6172b0fad8374c2d461f6505dc486ee2da6091b0fad8a5aa6d7708890bf2820f42da61fff04ad82d6c12161f0b0bc5828ac2e56091b0fad8276c13d60c5b0b9e8374c16c61e630fb282a4c145a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c610f8485c243f62179306e982acce4c20c3b1d80879bc18fe2227068985a94120972618f69835ec108e09672630832cab8c30a7b061d91a8298c30c890ff285bc42dca0dc9049483552b0c30b753a805a1861876083b115e5c1861002083d0ffe8280c7c5e1ec1057a5be86478a0c3ea7d0c20f42da6173d048d8346c12160b0b0fcd8796c16c61773052958e86107a0c8b17f782a2c3ffa21f8a6d0c5bc4b54175a1841e85b4c10a60c5306e985cf4178649a1904c8246ae3435aa10fa0546865fde3a44b0d0c25cc1b3941a1841e87d6c19b6090b0f8587e6c16363a4d05b151a862d5a3180bd50c32b45dd95aa18f3883722d5431fe5041e85b4c3e8a17c50fe2928842e7a091b068d82c6c3e36090b058587c2c151617cb0b55859ac1bd61f9b0bd585d2c19b60c8b0bb182d8c2ee64bc1040085f942da617570f3787bbc1ba616a50b59836cc178623c5059f9e484170a08f119dd82762f2430b753f108361413b208990402830d43f5a0c7ebf10c2004111217e504828381413820d81063f8596418e2265f0bc252886107a1ffd05b187e6c18b6090b0f8587d6c16b62d2f0b698364c15260ad3111482abad0430801044487ffc156216b104d88335c2d6e09b70bdb829dc1c025a41059b82874878263c1150052f069d0216d2b9e0c264c2d2630deb1e0c2cb46f3543c1841e9230416c61f9b048585fac1236173d2160879b4173a201eb4e0dd1042fc949c18600820f42da6096d0f36832d412060b9d0b7985f7454821645069387c242fae0c3b0fa38fa04184209f4b160c26d412d942c184c9825daf9830c3d0fda8597413ea0df50bee833f41c4e0c7d05ed87c9ad1830c750fa052306107a4f410bb187e6c121617eb048d931042e794f41841e9850486825341046d8336c16161f0b0ff582c6ce28153418b69995041ba54341841e85b4c3e460cf30b9e8cde41a3555418b2e91102ca836241041e837ac121617eb048d9c5068f02173ca8a0c5e843e816141841e85b4c3ffa17730b9e8246c1636090b0f85837ac19b65240ad20d7e0412ed6a41852e879b2948316d32120949061ba66241be20832da84836e810b695f1062da60db30b5982eb2988308031f475d1062c8a0c1506225910617b6087aa220cc5ac1912165d1e0c837c43de22b2306e458106598e37db12655fe062d6a096cafc0c20f42da656813dc088534be022ccea3c0c200c12d97b81841e85b4c2e7a091b068d82c6c12160b0b0f85837ac3f36095b0ff58336c16c62a3f30c082d4c2ee60dd306d982eb4196d61818b6985acc1aa60dd33740c33cc3cd94e81986f8274ca8015681841e85d8c3f360c5b048587c2c12360b5b0b9e8853473e14281b8408c37c64d216d304ad82d6c12161f0b0bf58316c16c60cf30bb9879b2e103083d0b69828f4599e4d012f80c2f0c2d660db305698356c16b6175b058587c2c11161e6b05f58316c2ed60bad05b1838d410060af4a680ccb3c2ec57501864485f943fca083d0f698dffc1a4a0b250f928385c193e179f06aa8202c3f0e1fdb040388534f4020a3d32005e8062da630df04e995004d8021763062d8a0bc3e16081311155b0062d8609c306e198002a8033f4f041e590062da6214d16678274c5ffe16c305e185f0cc0030a1f0f278214419712fff9d138a0ba6fff0801044485f94107a293f060882444162e0857062b8255c1402175704058b1fc147a337f0bb18216c18b60b0b0f85879ac15d60b6b05ad83714107a16d316678334c15a61eb3050185f8c3e1a2e4899bfc5b4c429a2ccf04e982acc178616b3199582a5c15a6090b055682d6c12361f5b0f858316c784236470bf34b1fe2fca2fbf0bb18316c3e160b5b103fc371464d230de97dfc5b0c537e09c306e182a5c1bce0aad0428822c411760bdb0b338aafa537f17e518dfc20f42e7a091b048587e6c16c60dc5151f4aafe18021fe50f69829f413860dc3054b8379c10a208b1065d87f6c100e1e470b638853461be0b73065982a7418ca0b8d055c828843e69293f8bf28fd7c19be0bdf04058bf7c63be323f11e24a8fe66563a7a991fc20f41c16170b06458242c3e160a8b04ad8336c3e363b8f0b9e4bf7e63be23c513efc20f42da60e0b0b858bfbc12161f0b0ffe87c8c12b60cdb13c74c77e563e17630fcd8216c18b6090b058587c2c1236169b0fad8326c16d60b5b11cf8797a51bf0bc306e94c37e6c9e3d4e906fc336c1ba53f5f841e85b4c46be0b430ba18258c66bf26350fcd48d7e2fca309f04058ec7c454e3c5f041e85b4c74be2c5e9f2fc5f943d8a378911e24997e1aca0c489d2fc7ff43e460dd30b598ae7a78bf305f162fcbfbc4789345f9bed87f7248bf16d30b59836cc3f59305f99cf820f42da61ec30b3e8374c2ee62b9f9b1a82d4a673f341f041e48e7e1002083d0b698ca7c15ea17d505ea836042e7a172110c787c8c3ffa0dd30bf182d4a653f0801041e87dd43e420d810b608d5e4513f08130bbe4c27e189e0dff0bff831fc643e211f1d8fc8f14563f0e0b0b858242c3e161f9b188f4d47e7b82170b142687c2c623f38450bb14847e13860dc31a174b87e196608931c184987e111208290fe487eb2643f083d16d785b0c603e341f8b9e87c6c15160c8b11e24c07e2d6a27ee900fc7cb46fb617dc97f7c382c725e170a93f7ccfbc3d7e396f1af74cfbe178609d5057a8a13c7c5d35ef864482ab451de0ca31217832bc15660a9d1bed82744509e0bdd0f9887b541aba08bb181482f6c3f223a409477c20042da63e2f05b182bd43f3617d504858382c2d361f5b06c08f0bc2e42352f06e94e5be100217e5070a8aee418c608db066d8f8bc16161f0b057a87cac2e161ed504ea85f543d7e0d810556824841a4217210bdc832bc6c8e37db122d82a745b52302896d7c96bc6b5f22a715dc496be1002083d0b6985d8c3f360c5b048587c2c1c16091b0b4d87d6c16d6173d0b5a82bd413aa17d50f5f83604155a09210b908d4bc1ba60ab312178340c48b631d91697c314c3ddd352f8f91894be2f26) (ReplayFast.packedGroup 6 0x87b063d829ec17b61fdb061d8341c2cce1f7b040387c1c2ece0abb0423835543cca5cc910a68213cdb1162c98fe185d8cad121f0cae64c2004107a1fff2fa482fa42fd21fe9040c82b9c11ae09f7044782a3c1b1e17011c658213abe931fff36c497e242efe08ff04db82c7c16be38b13304820f43da61fff314487ebcd4920cb3055991744147a32a9186f9b924e892099d053982cbc1b7e08bf05428204c13860d1918ad5b9263ffe08a918d58224412161f6b37c487e44117d6a498ff287ffc16e616e504f28c37c11de0b2f06c982564638974498ff287b4c13ca0ce5065985fe414e60c84a424c30f43da60863065c85ce42ce62664afc4c7cb4e3a16f898400822243ffe09c30bb193a2410b609110ffa82c2c551e0aeb060d82b4c191a0813044e5b6263ffe097705cf82ffc15fe0ddf38e882734e3120b2d36705c6262fca1fe50f6985de43ef20caf33448273a9d1317630b8695a266b52085ab344c27942f223278bd44c20f42da6091b0fad8276c6b12173cb144c5f943fca1ed30fff85dfc11fe09b7058f82d7c9e1217790fbc82cbc199e09e50bc8824c4196608a90fdc859cc19714f09841e87b4c3ffe4e0904ad82d6c12161f0b048d8316c2ec60b633484828f413860dc3186f822fc199e0b730b28832cc133a08a8b484c7f943da61fff22e88af0415662be10597578263fc60c1322e85382615a60cd306099dd42cc1309cd045887cc415a23e38b504c7ffc3f9a317b045f54826a5e217e4b104c2224191217e5041e87ffc3f621e7104b8834a41c5264310bbf823fc2f2e09b7044782c7c16be0aff0fd7836fc3d8a0a1305698256c1ab60b5b048582c2c3e160e0b06a5828ac2e560cab05d587dac2dd617eb050d8246c3eb609db05c5834ac3d561e6b05f58306c19360d9b0635827ac18b60c493c5882734f0e2173d0bfe8e2c4f6e24cf12978c5a94194a36891df58208c141a1faca678c22242fca083d0b6987ffc120a2feb06fc835941b260a9505228b4642d521ea904818300c40321e630f798a37c14597b718400830042fca1fe5061e87ffc3f9a0c2d0458822ec19760abb0b5d82f6c3fb60c3b051d8376c17f60cc704e387c9c2cce08070b6385d9c14f63e81062387d0418fa170904778355412420ad10bb885e841aca0d9306c08291482620959066782f64194a0a9910bd5e1c614fa38b10bf2830f42da61ed30fff93ac4187e59b10b52832941ba60ccf05b9822c411760cbb055d82f6c3fb60c3b0f938599c3c8e1fa70bb387d1c18fa0cb304498b794706208b4acd8c200418021fff058287a642d320d810667824847c4a1f40a758c5f942da61fff0fe682f54179a1fad064e8274c156616a50f618806c622e0905160d8bfac3d320b2f06fc88e84641178b18fff902c47162176319548fe0413863d78a058c5f94107a1fff0b9e99cc4187e08f91f2f59cc610020b751c58917442ec6232b100d82f0c48be0dc1061a5f4c615a626310bd65b4c6111216d30612838941c3e16af05098f8eab26375010fef85f7c7c9a2710a898c304c19323fa8a098c30f451421fe50f6987f6410f209e50566832cc101a3471051182e3294631fe5061e87b4c13ea0df531e8833f4116a17d90fec827945c3d64318f96882da8863398f0b695e0c6c9c20cb2ac18c3224d06329a717ea8372479ce1e7ab018c7b4c3cf60b7b05ed838ec1c4e0b670bee87f7412ba3c10bde8c7f9495a276d106aa9c744416e1f08b1e8c30f413ea0df5067e831f44e420b033ce85574612160e0b1d2251746599e4bc0bce8c300413e20ba10f3c82f92e3a31ed3043d829ec54820bdb061d827cc2cce23b2bb68c3224108e0a47061d838ec14f617271ffb52b46191209290f948a992c5a3305b266882abaf9a317e50472831743de54cd19e8785f92e9a30c8906ae82cb42fba0e27069382f6c187609c7053d85b3418d21708bfa8c7c743f655f5186ed879ec769a0dc8bba8c324cd54241a12da8977841bfd5b518ff2952441b2a1f9532489f542c6a31f093ec885c22faa363a126a89778416fd4d518600830f43ffe5e51050c82464191e2a0106278799c17261fdb0f7b82a1c16895e518644820f42da665912ec88a8042cce096705b382f6c18760e3b043d87fec10760b7b0f8485c243f627d912ef087bbc10a675a106298374c3d7e173d048d8242c2d561f9b0bb185b0c2d660bb30be18273c97221e6f2dc8ced3412e20dc8a5c8c5f94118a0b05068c8214415717d91aac883222bb2317e50fff82bfc132631beaac8d36847d0165918fff9778415fe083d0b698a804143a16dd0bab82cfc18fe6a910b9e93e841236085304858374c3f363c2f0bb15aa461002083d0ffe8280ce0c23e2f057a8360413aa092119f487afaa92368913248de244537e17febc48c264c2ffd589191e2834fad1234f112f8887ffcfbc217e5050e92f84d9c15f118bf292f8416fd4f11864487b4c3ffe6511070e824743e1e0a7f06ee8349c187655110fb78ec042f5e0b7f0bf287b14e781551185c982dfaca230c01061e98f84143209190b73904443dee0b93062750446111217e50ff2820f42da6168539f09af849f421ffd070185e4c16c60dd30fcd8296c1566090b04458352c2e560a6b3bf082d143cca1695067289ba442f208f705e482bdc2f720c490b5285aa42d8a0a94bbf0c321c2d0e0bdb061d821ece4c21f08b5f0c5f9497c30dc539e05cf862e1221190ba258f863ffe6de13ef0c2bfcbbc3099314df5b786107a16d339b085cf41236090b0fcd85d8c16c617230bb99d384d9c20b93267085f943fca16d30f69961841ba64bc1055985f0c3d8a0b4f06d782e9476020c3b04238259c72b16ce1ac3082cfa99c3750105b75d386f1c25c610b84593863d3a0b2d1bd05e386191216d335b092d8417260dd33ad082acc3d7e08ad1565882dc1b920a690b348feac6e4217dcadb0cec04444d6b61ae3087c2296c329bf27d05cd86107a1ffd05b187e6c10b6090b0585832ac3d560c5306fc85f942da6586104c982cfc3dde)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b068d82c6c12160b0b0f8587e6c12b6096b0ff58386c19b60ad3066985ed42d2633eaa97cdcde412160bab0bf58286ce9f16cf996678aa3c5a6174f98fff8264ca1721e6d24e082972b1f3166906e45a3e6107a173d048d8242c2cd60deb040d8256c3ffe4bc10569837342fc60c3514145ede62da609d30be18a9343cc57379841e8272c2f96095b05698334c14260e030ffe8f9acc1720998a2bcc29d42cea0c7d059a87d0292f309e90ff25c5e6180209e10bf087d0282f31fe50630827a4107a5c7932dc8246c1636090b0f85837ac12b60cdb15dc9f1e41afa0ad304bb5f1e65fd20976ae3cdfee412ed6c79864487b4c3e4e08a705ed830ec1c4e0d7b04b38de842fba50798b4e82a7442c20dc8bfdcc5f943ffe080b178682e4c12b60d5b048582c2c175617eb050d82fac108a1e6d04b68bfa416ca0a5d0fc68caa2eb731f1906e185df2cb7317e50beb9a6e410160976b4dcc7f94a9720855235c546e63ffe3e4d0409944e47f521e630bb182d6c3faa1ea31bf451ae6107a09770409944e41ab60b0b05f58bfa4175a0b7d058e8a9f46f42311906eb552e63fca2a81061d820ec14f617c5149c8cb9cc6a150b9a16098b02c173166b06f58206c3f361e6305b187f0c2f863beb061a836b2f67317c3069c56ce62e261facb59cc31f4166a68c0b99cc20f43cb20ad90b9e82c4c16095d398f709b4e617c21f40a69cc5f94107a16d306298214c2e7a0dd3064c82c4c2d4a0b04a89cc20f419a60ad304c98a962bc7308010f30893aa9c7308010f8d82a2c3cc2176118825e8e6546269c0ad1cc5ab475716a398b218377a947376993a1c827344a220c3b041d829ec3e1258310b845d0e6efb2097705cf82ffc109e0ddf0bf29dea411f26ce0a81cc22243f36085b048582c2c1a9608cb185c5df662fca080b376c59f6613da1f9ea3ecc2004107a16d30baa87d5413de1f5f0fcf82bd47c5e0d6b05b585dac12161f0b044587d6c18b6175b1c695a7663d960a6b108d5c7663eb651d984858256cfab141d986e982f0c3fc62768b76cc2004107a16d32dcc97d641a7a0b3d04718338c15c61e57049f87efc94520b5304ad8356c2eb6090b05858222c1c160beb0bb59f164157e09d50bd682bd43e427f59856083602beb30801041e88534c6b20be90bf487fa410320ae704fb82a3c2e0232ad1c6558d662fca08f92cac5f5662da60ad306698a51c3fc655598b498baa2cab308a3125451566164217210522565661002083d0b6994164ef5242590baa87d543ebe1f9f0b2f82bd47c9a0d6b0bb585d8c1216088b0fad85d6c15a62ee9066950966a8b27c59855689444489e293910189a182a8b337ff0fef828fc2fbe3e4d2c9885d8ce0b30bc322e854166c4521f2d12888913c52720c3b0fd8820ec14f66d31115e8e0a49c315b998400822242fca16810f4082ac42d6209b10fc482edc18ee0e01059b832dc2fda0dc50bf2823e485014999864485ab48d4229391227830ec10760a7b341853a66e7820cd2bb4cc2cb44a220c3b041d87eec14f609470fa38229c14ce1f090b84962649a315c9984b2821645b894c99866d9d2663e16170b1d225926616c62aa93d445e2662dda3e4cac4cc300419125541156583724c6a21669053482bc45faa17dd0fa08389c124e0bc106108a0c417b61fdb1b8a827d412a616c704c68c2c4129a3faaa68cc300492320b8105e095504403e31d906ae82fc292330c01061e87d042f425ca8a08cc374c3d261752af0cc5f94198a1eeea70cd7d44191176198400820f42eaa08d50b2f826bc142616ed3e985c86618020c8906e4879ec12f60bdb0fed87aec2f760b7105c082fc288330bc30fd95e0662fca0b9f070f8202c2dda6d30a80cd86843da56019864485f9414920bc93f748202c192a51e938f4825dc173e0bff04ff8213c2eae0ddf34f482cfcf3d20a7b061d8211c165a1fe525689c7441aa979e98f8482cb4416d69e985ba9dea446bd71e98fff82bfaa3d31fff04e69ef4415fd7ee9864485f943fca1ed30fff9fea412521f290bd28219414ca1f09043d829ec17b60c3b0b3382aec1a4e0cb305b99d9a4d1d21f79066785ab495a168e9b304903a4e6d21fff29b482c7a81d317e50fff823fc2d9e0a6f2568822b4157e1fc305ff87efc3d8a16ed1c935cda6c6d25369859692b42c6d31fff0bbf826dc111e0b5f066787ebc2fca083d0fff82bfc3d8a4e6927048c37c16b60a3d0f859174418b63f38b734c32b411614e698fff90ca2ecd317e50fff901a42efe08ff0bcb826dc111e0b1f05af8333c3f5e0c3f0fbc9d1a4139a6a08ba34c7ffce0521fff057f85f94107a1ec5186f828f45ffe17c322e8501a612ba0ddcbfd4de72410da53293dd49dea68f520b3f0576831fa8f5309ed18f25eea619121fe526d4834a43e12087b053d82f6c187616670423926a29b530b2d0ff29db443fba0d55071382f6c2cce71a8a4d4c3554e3530c0106449aca43e1217090f38825c41a52572939e485e8413426aa8bd54c5d5c2dda1e96b554c30f4e9520b2d1bd0830ec128e1f472e54c37d413ea4ca9867e822d2e95308ad1bd087f7418760e2704938251c3e8e08a7043382f6c3fb60bfb05038361c138e1767251855ca63fca1ed31f4085b9418767830b594c2cb4e3a14b2984bb85bb4196d53298fff82bfc865316ed06df5f4a63f6a08ecae94c222444d20d5106245d4a62da60dd318d4890aa8a5317d90f3c5e4a62da676290ba98256c16b6090b0f8587d6cb8520c5b06e9833cc16c576298b6987a4c83420dd2a314c20f42da608e3067185d4a94530bff0fdf85fb4127d622985cf8387c2fda1feeae14c20f42da6091b0fad8276c2e7a0dd30f9187bccf51208530f775c0a615da0dbea814c20f42da60bab0fad8276c148a0dd3060187bcaaf930aed0f4b59f26508a083ca3e4c2bb42e7d7bc985768387ab79322310bb15af26166e0aed065b5cf2618021f411c9482fc287930801041e8326411323d80a6e4c5b4c2e162fef0f8582a8c41bd79c98ff2988243e12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x635511e25975652f22a00a2eac2b2c10d6211aaceac5f94107a0cb704bb8275410165ad5057a85ad4adaa173d3dc092682adab09c32de48bfa28dab41d90b695eb561b220ab8ad6ac5f9492aa171535aa5cb56138654d4a96ac8ea4199962d5857a820f4156a16b50ffa95d542e7974d584e19c162a9ab08131fd45935671d208baa26ac32243da60e1d048e834bc1bba1f2d04e88d63a81ab0d2735625fd563fca0c072fa2821942f220cb8abaac2224138639811550820a415216b55bd2a820f296ab4dc90f618ac7aa6ab0e130bbe58d56563e0bc30b6985c2ccf922fef0f8587c8c41bd6555841e82bd4478a67c904018bfba92ab083d0b69835ac16d63e2f048587c2c12361f5b062d959562ec609c305e189a3af4ab0d6b05b585dac12161f0b04458246c3eb60c5b0bad8334cb0aa083d0b6987ff4152628df0b3156156bb0a173cb42ad8064947148558400822242fca1fff064082a0410220c1105088384412220849047385b9c1c2e0b1706cb85e5c18ae09570500834043d120b89047c9a652eb2b083d0b69828f42cfa09a30bb985d4ad32b1fe506309a19413d217e50b6991c5419da17570405837148ba2332b348a92f048a2a09d305598242c2fce17eb050d87cb43fca1ed31ebe832cc13ca083d0fff87a5c549a6cf91d1382d8c14ba0bc339e085c8c10060d6d054b89e1c2ee2169d1c6451c562fca75250ff29c1143e5a72152e8a82dd4cc2a60193a1c57456112e17570bf283714a0ca7aa9348a5145614b20ca31ec682d8ad22b1fe52de291744b3ca332b06f38242c15f2172b048d85f9c57820db8b30ac7f942df23ac50bf3967949f0a7528b90ac7f94107a1f45042a947942e7a091b058d8242c3e16168b0b35833ac3f36095b066d85d8c16c6175725e091f9413da17d1166382b84a7ca1fed051a51f962da616b30ba987f942f8a0b93060b54f962da61ed306e98c6a416e617e706598ef1c738e1fdd054b82c74161959e58bf282694f67217c316f1547963fca1ed30bf885f143f8a1757060b8205c3cb20d932fb28b31cb9ca090b05d587d6cd8ca0ab3065982574403d5ce58b6987ffc2f960ceb040d8266c3f36095b1f3585d8cc5a2175331c282c6419ea16b326b257d962da61fff2ab28242c2f96166b06758206c13361f9b04ad8f9ac2ec6175331c282c642d660a3526b2c2274161a0822aab2c5f9417561f5b363287f8c2ea60d5b05ad85d6c16161f0b0445879ac17d60c4b062d8262c1856176305708f9ac17860c31061a828543f0a08050f4b9eaa448bd6c658bf285b4c1ba62ccf05b287c8cc9320c6d05225a196107a0a3d053e98192a0cb60193b4c581962fca1fe5041e830f43da617d104f49029419da17570405837145da630df05b9888242fce16f9345285b0c12fa0dc30b3e8270c7cd60de7056982a5c3f32085104ad82d6c155a397b04588242c3e163d7d061d832ec17960c5b06598229c194e0a670fed82d6416c62abf054e831f42d8e16850b9182074171a08750f2985bd41b0568a58bb18316c3e160b5b103f85f92814b74252d9285d8c10b60b0b06959ec94758a504536925ec963e320938ad92c5f9417e60b1515dc9b4943eb63ac50485824ac1a716d258bf295494ea4b080b0bab554963fca1763042d8316c16161f0b05758326c3d160b5b251287d14d44a0b750fe285d5c102e2c7f064c8304c19ea177cb512d089415c14a258bf29b09415c209c52112c5d5c3d2e1fed18385b09655426485054b5d0961b8609c306f38eb14152e0aad0428822c4117616bb05ed828ec2cce0b2715008afa43fb977c586e187c64505567c5abe48225a8f8b0c3b041d99b12b78b083d25e08300c1c06292aa9e2c30043fca086506328e58458220c3b34e25d716180209671ebe830ec17c21ee11b145a71610761731045885a84da7161c586c887d02838b1fdd3f62dd2142fb95ec586638271c101a16ccbb62c5acc2ea556c584e8829e2cd8b2b0b060051b162ec60b6306e18af02d58b0c890f9685f7412ba0d5d2162dfd141b917cc5864487f9410ca17a5059488f1c4b7208b0a262c5d8c16c60bc322185a3162d5a085ea462c32243fca1ed3053287ca443d17f4599d987b4abe8b0c890ff2835ec120e0dc90f7285b4412f17b4585838221c2ff20884a5a2c20043ee20a450434822842ea17d4586a591e14121609c310795d51610b20caeaaa2c2c6413b165459500879bc2cce096705b382f6c18760e3b043d820ec16f65e45b02287c22dc8b083d048d85cf43f265028b322d57443f35464584d08d83af48b0d5d0f688f06454820af10f84830043e5a17dd163482c9c3e820a3b05e085aec1a6144458b7c87f92f08b0a2b06958f09ad08b74990ba5521163fca70458f2a94116808a2a00b022d6e44191140458f968de6aff0b16ed22e857e1613a216f90f9853e164f022aa91edd55e1617d217e904ec51e16107a0d4b0ba58242c3e161f9b058d8b43ac70b0a130ba950e162fca08f93cc257616107a16d3066982b4c2cfa22eb0bb98598af30b17e5224285f943fca083d05f9879545402682104bb8599c12ce0b67051e8371417b60c3b071d8c37ce782087b05bd8d4ac19a6635104ad8f41c2fad4c85861c826e2e90b0c89283c87b4ac90b60193e2c512163e5a708506e2825dad10b0dc9057887d02e10b6085065b542163cea1f40b042c5f94107a1fff20bc925e4ba0a17f315dc8236c19b60b0b0f8587fac1c360b1b0b9e9a014a1720a0335205741618c2083d0b6987ffceff24ff9059b990142e7a091b068d82c6c12160b0b0f85837ac10361f9b0ff58386c19b67c0505e687f34940a17751002528162da61fff04b6859b43ee60a5cbe02c5b4c16c617633e208a1042ee64a40b202d2014121617eb0b5a9a0168582096ca402c37ac103616d30fff9690411ea1fcd10025bfe613267f80a7fcc2dd4f3f177f98ff2820f410aa1fc53410825dc1bae0a1305698256c1ab6090b05858246c3d560beb060d8366c2e7a520904825e7e6107a0977297c85cf4d1f2) (ReplayFast.packedGroup 6 0x59edabe68b61c6456748d1b53547b62fbe1f3711e2507b619121ed33c76973b454025d6d07178b61cb29a1fdd0bee85d3c5f9608bb05ed8357412ba1e7b1be2573b62cce75c505ed838bc1176594d3d508293af1db78990bb18270c17867f84b876c7d343ca21fc104fa503b62fc609a511dd57db61002083d062c829641b02173d0f608204ceb715b6d8bf28284c194a0b19070254db618020c3d05fa915e41be95d6d840082224fcda0ab10b5887ac413621f89041b85adc1c020b010b448362496527084bf36c32243da6552d3fd682094164a1f252c368247c84da752d0fe7529b611760e27373482a343fb9426d8ff285be4645608bb05ed8281cf13209d105b185c8c12f1586d8ff28376c17b608bb048f9d4b4bf0a1fcebfd6c32243da6672d285696eb41bb67bb505ed83874430d5bad8ff2906b4f35a09bf35169ecd43e9e17c50fe28bbe42ede0baf23628216416327eacbcd6c32243da676ad0ff29ecd4125e0b952be6506b6ea5a5eacbf56cac447cd55ead864487b4cf55a76ad870e834bc3fba25b919155eab62fca1fe535169ecd4172a17c50fe295f34179e0dcf05278284c16325f0d065287e6c10b67db5048582c2c2f867844a856c7f942f2a08552b665fcb618020c3d04418a0c41af20dd10fa059cb61a3e1fe50be89a8b48baa69d90b278242c1116091b052d91b142f9e16f92e165d4b6411a6b4caa96de4b4d25a492d3dda5e4b61a3e614d04df5a4b6a25a492d841298534123d512d8ff287b4cf85a0e1f15fc824bc2df239c719159d714af9a0cb33e62880c2d45b0c890ff2821443df26e6929e29df32f85b17d12616570b66fb675c51265530b611120c890ff285b4cc29a0c250512824942f127bcd042a82e54af9a17cf3ae68593cf54277cda4e6880c2af9b322b10f5882dc40617bcd844487f942da60c250512824942f1255cd3ae685f3c2df239c71b235d7363cc251ccaae6c3224668a164f042894f1443c249cd8524882dc7d9151cd841e9df14bc72176106458ec1415160a5910fc55b362fca54cd04af8237cf76a5775061d829ec1bbe080b06e297332f99b0afd0bcc573363e121fb1156590ed4ec3154cdb7269e33412fe774cbc66da3342cfe774cb466c5f943fca774d05bf8202c1b8a6f4d0b7c834bade9b208d35a6826faee9b7bb52bba830ec1b760a7b0fa392d32d69b16ed2e4652d36180217090f848ef443f220b910fa082dc42f424e1904fa82f6c151a2186bca6cbc14b29b78990b7685d8c2f860dc322e858536f91a095b04858382cbc716e4d8f698350c3e660c570bdb87bfc989a17e50ff287be42df20acf0b978bbe41bfe080b204691b12989b0801060082224191217e50ff287c54112a09150b628331418de0cef1d80830ec15760d7b069387f742fba17bf058e85a741b920ca904b4859a42e12087b05ed8376c3df216f9069882b3c2e5e089105c88bbe4664235210fa091b1418920921281c821c41b016e8d86008322410f60a7b05ed830ec3cf60abb045887cc4e51b1f9105c889802c51b1f3106d087d02f91b1fed2e46c2b4c2fc6081322e85d2362d3a1fdcaa46d19141801648d8644825ec2d8e0dc93446c5a741c520d8cb846c32242fba1669187250236f13217bebf86c5974fa515f0d8b6982d8c2ec617c306e19e4a4ec520af3164498e12d61b0c890ff28e91414c20d6124ba8382c1a16170b06458242c16161f0b05458362c109617cb04358266c3f36095b0fc585e6c2e960cdb0f8d8b464577227f905b185d8c2e46250f2f3a90bd416fe0c4f06ff85e7c2ffe1ebf06578273ca9ea577533ba9eed415f20c3b053d837ec3e8e08a730fa829543d2a17c50fe29d1d455964a750f77879bcebea0c310f4882f241b920d5d05e887b341af20875063a83362ebeb0889041e825443ea20d7905d487e645e023e6b04be8208ac3eb0c010ff2941942e120d950fca8a8042cce1e6705ed87f6c3ff60e07163e87d041a6a0a51387a50bd62fca16d306e29d654c74276c50411553d62fca0dc505bf9a3d418765774b47ac7d14b6c25e18b87ac30f45bca3715063e82bf415715f75a4ba995d2deeb0d2704b39ddd6540224caabbac259caae96775b7da9eed45402166704b382f6c18760b470453966d286eb09f505a387d1c17b60c3b0b33955d654026cb4b2bace914191622451990565d62e9641751a90525d62fca09ff04059991469f1417594b88851afceb17632f3ad71d42da56e7586ed820ec17b60c3b0713835ec72817a75861d87d1c18c209f4a53ac271c1b8e0bdb0fed8389c3cce24caae3ad21d451d16c7592878bfba98eb6845168c5d1d6140e0e0705ed87f6c1c4e097b0f339071290eb083d05b185d8c3e4637f8a03ac590c109d7fb5850e82cfabf6b36b906935bed6115a6c79365a9eed418761f472cda5eed610762c69061d835ec12ce74851bd058ed68b6a1fe4a1dade6d43fc97db58b6987e6c18b6090b0f8587d6c16b64118a2dac5f14c6a179b58fe297912b36b0c01061e82fd41bea0935069a9421418f97eb58644820ec58d20c3b06ae835ec9a6a64e106e45ead619127179041d8b1a41876095d06ae9d4d2856b0d4b1c558242c66556cb586bd8349c12ce7ec51bd0592d63e5a345ea25ac7cb43fba37a12aa08389c164e0c3b05ed828ec3f760a7b0f3d85aec2e126351069882b4417e17b358b568f2dc93316b35ae9c83002966b3e4d0bb15ccd63f6a165d0bee8389c17b60cc704e38a6da9a6b26790f695d4d61af642c4aa9ac30ecca6b0d7b206a514d62f721eb915e087c641bb14935840085c84feb27338b09ac7f84a0c94135840095e1410795e358b38836b2dc6b66c5271ac376c10760bdb061d8389c1af66ac4ad1ace2c4e4696a358b8e8384c3f657235840082224986a0ab10b58826c43f1259d4a61ac22242da62e0f25ea8270c1baa23c5047087d84caaa0e0b0b858322c184a0925048587c2c15160d8b0495833ac11d61f1b11c298b5297ab083d2aea88f1419160a8b0f8d85cf42d6a0af504ea8387aabab))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010444820f4156216b104d88362412ee0cb73b7e9970c12b60d5b048582c2c2fd60a1b048d82facdff24a050b9e87dd45fd173c3b1e19fe0c189d63c3bee19fe0c2ffd7dc3b6e19fe0c17bd6dc3bae19370eff06179ebae1d270cff060d76b2e1c5b4c15a60cd3289c85f8caab149c3bfc182dfc18fe7ec33f0187afafd871fe5041e88f1412c20e0b068585c2c1916090b058587c2c151617cb044d87e6c3f161f2b066d87c6cbc0647430b7c87be4195e09cf2c61cd70411ea6f430b9e8af0414b21e631424830e47cd56f438b698370ceb721e630709895c28e8716d311fb8df6c808a7efd041c822ec19760bdb0fed8376c3cf60d4704e387c9c3ece1f7b0b6385d9cd9067a4306e182f543e321e630bbe827642e460e130fcc8374cec0616a306575e90e107a0c3d0b6987b4c2e7a17fd063e9910c153a62830659832bc16e62bc11edc5910e19121ed305ee825741aba0cb306e487e44b4066602a021dee0cef057f83a3c193e0abf071f311fe5822c29f0723c53bc1c20f41916378918fc51e0e478a7b83841e8382c1916090b054587e6c12b61f1b066982b4c48d6167d15845d60e191216d30f6983464513e16c30f618374c16e60cb3054e82f741aba0dc90fc88b01c62b21705044959a0e2fca45d505cf8242c10160e1f048d8d56ca2716283864487f943da6175d2cfe5b20e18020c890f6882b44ddfa0dc90fa085a74b40608a906108cfc417b960838f7287e8a81070c3d2f6293bf419996f03860083224187a09d10f98822ec19760bdb0fed8376c3cf60cc704e387c9c2ece1f4106e482034716e0bc9063e829f45a0d790386e68fd1cb91969038f98822c417221f9106008b49c19117e038fe6968d2bc070bcd363a5b80e17f60a072d7e5d80e17f60a0722945980e68e20c2305c65e80e11b20b44ad01c32242d3a092918ac5c80e3fca1e551500993542e617c03a654837d2b8070dcd22625b00e15660dc905e48b41aa8071fb506665900e3f2233e0a201c250c3de97803b59a90112b0070c01061e8799ceb8a1fdb050c838641c0e56c4affec5b34199a09750fd15dff610a20b22abfec2c0c3f4567fd864487f7441520e27059382f6c14761e7b0b5d90ff63e6208b1046888fc2dbfb1fe50f698302c14160c4f0bff8de6c196559fd8b4e82a741b920cb30f728c5c475623548bf7ec22c43e626efd85688916a9dfb0a8306ba5dbf6179a5c8d05e68aa3a8dfb65d5041d5ebf6bc120ad2ad7ec5f6414f16afd843d87c2295fb17e504ad8356c12160b0b0fad87b6ca9fa1fe30b5291062a9fb16d3387e8374a89fb17e50b698274c2d4a171d236a5c3f66c7616a31b5d583f62e3a547ca07ec284cfab2095b06ad82d6c12160b0b0f858382c12361eab05f58306c1b3609eb26be8200411120ab10f589f2f29afb1fff205e5d5f61002083d044c832641b02173d06ac836d4cab1717d840085f94107a16d30fff82e4c84fa0899064c836042e7a08f106ac82ed4148a24a906b682bcc1aca0a5ca13ec20f47cd61e590b9e8270c3faa289eaa3ec5f942fc609a513b45e1f61002083d3eac8256c1ab6175b048582c2c11160e0b0bc5828ac2e560cab05d58246c3d560c2b1d229daf41bb22f053cde8876c193208990b9e8af0443ca0d8104c982ed4495179bd8400822242fca0b9304b282164148a250104dc826a416420c4d05a85daf62fca0ca5058c96db47cd6493506fc5aaf6827a17e4a55ec3224f48a721917fb834a489697cbd8bf2820f41a0a0905064c82a94a412173ca25ed72642fc978bd86b8825c49c320bdb0b2382d1c923160bdaae88256a817b3a4512bd5fcf616325f3d842c8f9aade7b505d3d9a53cf6867a1fe4bb9ec382c2e160c8b048587c2c151617cb0b558256c19b61f1b2e9e50cf63caa179525a6574f6107a16d331c28364c2d26173d06e9832644e7a0d851f35524f616f62acb071d82d9c5401413d865282c6416095e3da42a968f42dda763dae46954743e5a1fff0696822fab47b1fe50fff9ed743efe0cff0fcb826dc1b6e0c8f0b8f85d7c14fe594d0b769e264966a73c10667972345da642b505b19d35412b60d5b05ad8aa3c411a1723045f8242c16161f0b05978382c2f160ccb05d58246c17361eab063582be418c21fe50fff85f4413a216e90f988e5ec7afa08bb061d82f6c10760a7b06fd87d1c114e1e7b050390ed4c76a1faf04779be842fca083d2cda99374978209a304be97d747cd654dd868a924d2c9bb0c01041e830f42ffa0a3d063e9a42419fa0d7904fa87e8419b15f5d8bf285b4c6a560cf3054a92d14154a3d40bdaec3184d6b95b5dbdda9acd2d6bb0c890ff295974e0ba0cc90564821dc3cee594d0b7692cd43dae5c8d3a6a88234116e09d7057c827a413a21f31045d85aec17b60a3b0b3382c9ceee9565d8600832243fca0d11058885c44b29a16ed3c4c92cd417ce5c8d05b185b0c411a17230ff382be413d21f313c4e832ec2d2a22f4b82edd4b49f39505d8ff282954540229390b848f39c2ccd4f9d860087f94187a699d066a82b542daa17ef06af830bcb29a16ed259a8353c2d8674d5057c8297c13d2085104e88c0a41aba52d4b4cec7f94ad3a08f72ca69e2642eee0b63057c85c8c3fca09e918fd55a76f29a1fe504f490a72f53b0c890f69835ec1a4e3e41070e824743db9429d864487b4cb13a0b250f9287f3cf1320b630b919e27613a231f4ac4ec30f43da60863208e82ccc14ee08bd0f5e822bc2dda4b352e469d35412b616bf04858382c72f60c3b041d87d1c2d4e09432c489747618020bf506fa834d4d181551d841e85b4c12b60b5b048587c2c12361f5b062d9595416c5411d860087f94187a1ed3240e9efb43e8608c3066182b0c2e5e594d05679fd541876083b04e88bf2c11760bdb05038271c511e0979056685a543f423af50fa05207619121ed3070e824741a5e09dd2ca68389c164e08cf05ed828ec1bb63baabdf6cc6041876083b20f69dea4b91a095b05ad8242c3e160e0b062d85d8c808a2a0130209d354a3d9) (ReplayFast.packedGroup 6 0x1fe50be282ffc658a080b05a987cbc1ab63bc7058585f743fba0beb058e87efc18020c8905d6826b43f621ed506848fae42f42410b8b3485db417e15e0b841e85b4c16ea4c0b04718795c18ee5a0abd05d54d476015a0bb10585f9494170dc505ff5c82edc6a6854a905c31848089620b8bf282ffc10162bbaae05c2ab4f76a59eca605c5f94a016085705db823e4b015780ba1da821bab01717e538058202c13fd700b99af89062a0171fff38f985e5c136e0b1f1c589dfca9fe70a6326425dfce2fca1fff3d7982bfa8fe73a7b14f85efce2f960c2b04858222c2eb60ad306698364c3d2622eaaef9c30ac71d6088b0ff18a792abe70ba30441835e28be70c89041d8f89418760a491c415c7ce3fca09e90f9694bcc97c67e030f9b8307c2fca08f90bf287afcf5e7080b06e29fe0ad5e70c89055d835ec733552f38bf28303495661f450b8a82254182a09152359963cc2fca0dc506bb563cee1e617e506e285e7ae1e740f32879c5f941b8a0dfea079d3dcc2fca0dc50bff5bdce1b8a0c4ea7b9d9dcc2fca0dc505bf59dce2fe217e50b628371418fe1f5734b95cdce107a16d30be1830e413721f2b045582c2c3e160d1b046d87a6c2e7a252f06e95a5ce18c21f6104b087b642db20b9f04bb88f141c16170b06458242c3e160a8b06c5824ac1bd61f9b0b2d838ac19b61f1b2f01941cc17b270731e1385f0c14725e7506e185a4411ea1713130f5c1ce5e0a22b6a839c5b4c478a226907058342c2e160c8b047a8242c16161f0b05458292c1bd6081b044d87e6c2cb61f8b0f95838ac19b61f1b2cd985a8c57820a6329aa8374ab36708890fff8798c2f7209b905a88376415126f430be1832742ce25b38ab59c300413423590a359c5f941b8a1756ad59d9b8cf76a4992a559c5f94a1660811047385b9c1c2e0b1706cb8315c12ae08f90ff283184d1664c5321295a2ce3fca1e5531e98a802a16757333299832c4186e17e506bb8202c11f27f82ab99c339c122e6332a399c34c4f66708bb0b5d82f6c1476166705938932ac66717e5047c88f142e161f0b066d8aee480861f56b299c5f9411f272330b5b8347cb46549338ff2830f410c616f90f7c9d8cc3d1a0d8d0b7e82c8aec670c01043182e441c625ffd0fa0568ce2fca0b7f04059fe0ae46742333e19548ce3caa58331500508ce2fe26682be19c7f9499a60bf30f2a8302c14160c612fe9820dc9b85583386448599c16ce33e905ed838ec11760b7b21fe57f4ec7a675d333e99fe0c1bfe6dfcb3e9c5edc14ee2a00bde9c389c164e0bdb051d8376c2d766cd2b1e9c599c16ce0bdb071d822ec16f66992bae9c300419120c3d0f698335415aa16d50bf782b7c13be0cbd06598599c3cce0b6705ed87f6c1c760ac704d38371c16f642d30b4e87d741b921ed1066650b4e10c61e8d3bfe85a32d9a75f8306005334e18c24c532869820dc478a170b0f858336c577240430bcf5434e18020c3d3a29830f4bca617bd0bdb99d4aeea70a8b0451887e2cea71fe5041e82584478a0e0b068585c2c1916090b058587c2c151617bf0be58226c3f361f8b0f958336c3e362bb92f019c64c2df21ef90b979630c159d5e53b6299694c478a170b0f858336c5772404306275694ec4a617e511e285ffc10164042b129c7f9484a771930bca82154b0a56c53866b98e4a98a717f129d15d14e15aa16d5056f8277cdf257853b73a83222b0a70c893dda924f477a266c50fc89e9141b917f9384588afa4cff96f93b20183224927a4a7506e487b441aba0cccadc9c389c164e0bdb051d85aecd2056393840082224156216b10f58826c42f6e0a77070082c042d120d8938425a64e62520c88a4c9d9b14e3270c89325a9fbf4403e169d045d8357446214e93844282bdaed271799044255a4ed9267a9329d1820faf52717e529d18207c1c7e0b3f0bef8f464183a080b3c819324ad92753a30b9b5324e100217e50ff294e8c112e0b37069f8283c10be0b3f0fef85f7c1016789932e18256c1ab6175b048582c2c1116091b0fad8326c13167fe306308df6c808a661304e187f54513e0d190b6082b8419321f190490836bc169e1fc505d29d84c3e620abb061d888046fb231d8bb09c27443da239a4b309dc84c13a20a2f15e08daec17861e62b909c30043e6208bb065d82f6c3fb61e7b06a38331c138e176704069ee8c2d9a40830b9182e043cc653e305e18f61affc71fe5041e85be43df20a2f05a787f0c3cc62bc128dc82df4de854be3a42a87f34152d53e38600832243fca1ed304318d29c5c320bd30fa082b443e6208bb05ed834ec3cf60cc704e382e9c1b92080d06ae82bc42d9a327130418c9d2cdc70c01064487f94187a1ed339319fbf46fb64045045d832ec2d760bdb0fed828ec1bb60d3b0f3d82fec1b0e0d4704e387c9c3ece093b0fbd8201c130e16c70bb38311cd906796305ee9910c12ba0d5d063e832cc1b920a650fc89418c3fe20e090f388856c1aaa1f4112a182f92f2c70c890ff2830f43da6175d054e85a74c5060cb306e487f641bca354918b88c9d418121ff1063e82e44cf460d54b931c3224cd8a0a0904048376c10760bdb061d822ec2ef60e2706bd8259c80c61ed1051883724a0c7169d2d01822a280c70c890ff287b4c2e621f9106e48d59c607167a39a58899642cc97ba3864487b4c12ba0d5d3601832caa7470801044485f943fca0c3d06309488c18220a1107088212411ce16e7070b82c5c1b2e0c5704ab921543f9a08f5054b85d5c3d2e080b3c4c9970c12b60d5b048582c2c2e56091b0fad834ac193676231bed90114fdfa08bb065d82f6c3fb60ddb0f3d8351c138e1f270fb387dec100e16c70fd385d9cd9064923053e8204c18fa75833adc8379c10a275230bf398a0c1746278706328248c157175238ff285ae47b763e090f6182e94a2620816a491c20f4187a173d0bfe831f4c88662830bf38af045f1176238bf287f942df23ac50bf39bd0c6d523dbb040a9ece2a44717e533419b08c101609771ad75b08ea84673c33fc1837faa847)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdb061d838ec1176087b05a382a9c1c0e083b045382deca07609cd211d833e4185a17cd041683184a9365abb0fc48335c176e0c7704bb88534196e43b5207e8375ab577693b05ff827fc189e0b9f0f5f82cfca9ea6775063f830f43e12170931a8995143f6217710f7793264748a0a6107058342c1916090b058582a2c2f9616ab043585eac3fd60e1b0f8d9b66c9a720c7d0bf2820f414fa09350b9e9056c3cb20cb50522914ee1ada081505b28b06ad277763b0f478906418b61f0b10a682efc16b60ad305099e02aec774a3b10a69e8ecc17a4628bd1dd1a6c3e1243b527ad528ee2fca0bf70bc7837148d35423bb61d9782cf3355c3bab6d830f2d8770c89381d9782c141e1fe1045887cc452721709241dc38a4596d703bb36290112a077083d0b6994f6c11c60ce3063b85e3c3dbe0bff05a98256c12160e0b1d229782c9db6093ea9edc2004111251db055885ac43d6209b10fc48335c1c6e0bb7070082c042d120d89063090e12a3b776db0f478337c2fa25e0b051f93b6ed66a64dabb6dce2c4cdb556db847e87c4acdb748db226d92b6cbc1668c53ccd52b6e2fca520b06279782c141e16ad2c01823dc411a0dc52e4682c3ac9b716ad379e5136e17ee0def2f059e00c3fdd48dbbbad82fdc1bde0b9f063087c24876a6a5b27adc7ec4f031775b86309216ceab608e125ad97dd4b5366b0ca5adc5f94141e0b3f31a890ed416de0daf0fef82314bc79755b8600830f419aa0ad5052f82f7c82b6085f1ee09e96c6a3d615bb54d820f282b708ad21ba5f96e1a961f4b3ea28242c15161f9b056d8e83a8cb71fc3049c5e96e4fbe323ead2dd574410d56a5b8bf282b143d8a096f1d8085aba84b73a45070585c2c19162b1f048587c2c15161f9b066d87c6cbce9685bafba9ac3290b763551d225c16efe1a536d0b819f30280b71fe50fe287c24f17a1708a7cdc38dce2f20b36abcdc20f414fa09350b9e827d43cb20cb504ec8340c148a69c1053183014a5356d9b861e85ff4160643c93f969d5147cd5799b8600830f410c60cd5056a832f4137a4403042f5fa6e2fca16d3065282c64152a3445162259a6e429a68f4a34dd010c74897a9ba2ac82002b5370b2d16bc5aa6e19162fef25aa9dd4aa53708890bf285b4c102a0d6505b283124fea20dd2aa4dc3004187a0cd5056a827d410bd689b85fa9b4ac1be9709b8600830f42fa25e0b3fd585d0418320a19070c8246419ae0bf70f4785e3c10821641055e836f4141e16ad368d9bdcc2fc96d1b8bf287f9411f21fe12475968e48d420c3b06dd87eec110e721b047b9a86cf0d62939122785a543dca0ce504e8882dc17e23e2b399a5a86e3fca1e952a355c86e100217e50ff285ae4bfd617c50fe28313c3dee0af704059010cbbe60965042c8f9ac2d820b1906c08348456fa3b44aff5ca4e4489e20b70bb882c3c16e21ff936f5907ac12360b1b048587c2c12b60cdb15dc9970c189d6deb864487f943da6177719d383554541e2fd5044287ce41b920c7313748819283d758eb064482c3cb5d61ef70b7883724189e3e4d30189c5aab5d717e50fff8259410b23505048585f2c3dd61f9b1f3591b143e322bc10f3187f0c9ed60a2cac75c5f9410160c4ea475c7f942f2a08550b7c87be411ee756b0bbb5bdae445e4534a7b5c20f43d465c030f318243c1b8657750b9e830ec14f617090bb88d414121609b50be59cdcc7cd5756b8bf28313c1016716b062d87c2c16b665c305875c5ae10c6178d329a830ec110e09470fa385a9c12860bf529358246c1216095b05699f5641bc64e92a935c7ffc8d8a08b50606828b4161e09eb14589970aa8d709d1053c8fbd43e61786b8ff2968e41aaa09d13c4e85e8c918a36a70f985feae111273ab0fc4838dc176e0c77059b85ab412ee214d0bf2823e4c72573ab8600830f4fd1662ab066a82b54d18a085f3d3a994d2ab570c890ff287f8413ea3eb905a385d1c3e8e08c7042a87be417b61fdb061d828ec3cf616670f9d82aec1a4e37a10b3d85f743e120d29143c58aae3fca47cb0fa282154172a552b0b569432cc95746a11663830ec10761f4729959c2ae18020c890f69992d4403e0d5d04ae832cc3d3a0dc90f3d82f6c2e7608bb045887cc46dce70eca995c3004ff266d8b33fe5f4ae5e1a0b933d1c5b4ae18020c3d043a9ace2aa5717e50ff7828fcd256080b059f5a4ae2fca1fe50630823e42f8a1fc505b782cfc1b5e40433df98edac905616b92e059af2c7752201f1bed9011418021ed304e88357412ba1fdf0f98832cc89fa08bb378182f6c17022b24a415c20042fca0a2f04b2821647cd60899058c836041a4251d91da259f2e80865e38a3e5c5f94f31608f92ee55af2e3fca0a2f0bef85be4b81563cb8400834843e420a4caee5c5f9491961fef051f82cfc101669caa2e5c20043d820cc106465a72e3e5a1fe5316585f7cf76a57753362830ecc90a17950b7c87be477a20a2f05a782e447d020b6f3df99fcf4897962cba71a99b143fbe65c33c4c8256c1ab6090b05858246c3eb60c9b3ff19a152919716ad3865d1d2ca1974e35359a5832e107a16d30fe182f0c13860dd906e985cf414b23f1ca3a5c7f94a0ca09950b7c9b92cf495734b8bf285b4c12b60d5b05ad85d6c411a090b058587c2c1116172b048d87d6c19360c5b061597db41ba61e631f3587d949fe56e4bbdda95dd418760dbb053d87d1c9e797a4b860087b4c9c6a65352aa09e91418760a7b06fd8251c3e8e0a670b8487c24f17a4919255e82e043ce20c2105e098d445bca44b50f3d8236417b622ab0fe38594c17a60d9ca3c5c5f942da61fc30f3185a8c57820dd33adc87c64134a0e0d059c5b62e2d3a0a8d05c8880c4c51a09f4a2c5cda244631798b8bf283714198a16c5059f879bc3dde1fe13d055fa2e2fca1fe5041e85b4c11c60ce3057187b7c127e16ad204583184c26a1ef9108285b3c941617e505ff8cb1410160b5306ad82c2c3d565535053d8ec043e120a6f0fd89aaf281171fe5042a8318463020c3b0fdd829ec2fca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3969042c912f411323e6aa5cbc30041b4217a1102887cc2872f1f470463830ec14760abb0b3d95acc2e11659785a387d1c17b60c3b06ed82aecd9a57197861e8218c5bca0bf5063e8b16c12856e97bd4b85b9c2dae56978587925e42dda507abd4bc300419121fe50b6987b4c18c2591706d882ec43f6e09e9055b8342410f60a7b05ed830ec2cce0abb1bd082c74153a0cb30b7682dcccb86095b048587d6c1ba65b170f6b87be4f5415b178bf28269473714b17841e8352c2e96090b0f8587e6c12b60b1b066982b4c1026246b23f985cf2f22f09e926f35645e3fca09e9367d5245e3fca09e92dae5445e2cba5402b08bd41ecac2e0a5f37ba830ec3e8e16a73ccd5585ef42e090f3d5a9379af42f7bb5250b85bb4161d4a17b8bc9379ae42f082d242d5485e2fc60ad306ad82c2c2c960beb1ff5826b43e3a1670b20bc2734ec79441786e287f94719617c50fe2904d42dee366b067b5005edfce5ab3237e99b12dfcf1fcd062f9a2ccb56557e78b6987a8cf6f24be706e956f9eb5665692b5f3d6acc2fbd4be78bf285a4c3eca6f66b1f3c790c3fdd43e78600832241b621f08b6f3c590c9bcf68fb283d5d79eadf6507aaaf3d57cc187965e78644835ecd3cd79e7871f822b4197d69e786939ea74728171e78bf29539c139a17ff3b7385afc82ce0cf923735db9e3f9a082d3233834fa8dcf41670bf28202c2c860dc53603821faa5cf0863043d859ec17b60a3b06ed8231c3d4e4f86aa73c5f9411f270e70b5f9059cbece08ad342d5c39e2ffe164331aa8e9143e5a6e66afb3dcd9c1a7d6f678bce87bca9ecf0c0105fa837d418425140a3b3c38b4ba397b678fff9c0a2b6cf0c0104d085e84199973678bf287d8c2dfe17ff04058290c10fe17ed1d8f9e96c7b8165678f219159eef52507abcb3c30043e826cd3063a8bae415755167842b8795c90a9416785569b99afccf17d13bd49782adccf0c3d0f6987d8c1a660957053b82e3c3d3e16df0b7f822f43d7a17d305199519c1a7e17ff0521827b4bc15546785ba9919e18021fe504319d69c10aa0a550be28aa041876083b0fdd829ec3e8e16a704a182fd41bea6ba7068483084d1816ba78600832242f421f410fe0822c42d760a3b05939042c2fb975a78bf287f943ffe5bc705f9879542ffe4fc72c1387c243f626927115e9389c11760cbb055d85aec17b61fdb061d828ec10fe1e7b0f238209c3e8e6351059390ed42dde166f05628284c2dda0b930fa98256c1ab60b5b048582c2c3e160d4b0f55879ac17d609eb3d93879c492320c0d12bd5ec9e11120c890bf2820f41b9256070654859a411820c4904ee82a94163a0d9d058287eb4181a0b7d061a5a49e19120ddb041d82f6c187608bb06bd87cc4907608b0a713c5f94457a08bb055d82f6c1876087f0f3d98d44876a16ef0b3782b14142616ed05c987d4c12b6090b048d8851c11f25e3cac13c322410f60a7b05ed830ec15761f31045895acc18d23e38a7e3c5c2410f60a7b05ed830ec1bb66af2ade3c5f943fca08630bff8202cda8e4ec70b848913c10f60a7b0b3d8265417b60c3b051d82aec1a4e08c70f5385f7412860df51aa487d345fee0d30a763dee1cb98e1f092063879ec1af60bdb061d822ec10fe22bd05bc99a6c2c865e3cae63c218c10f60a7b0b3d82f6c18760a3b055d8349c118e1ea70bee8250ca50e0df4a063c5f943fca1f0921da859bc3d8a4b4705bc87be43d9e16432ca6821fa968f0c89115e882dc2d760dc9051d859a463d56d47baa38590cb28d75478ff2829ec18762a810b7c9761ab28f0c890ff28218c2e121f093dc39411ce88e7c4705ed8331c138e0ba704069c91c3f4616f9105b963e4403d7247860083224e9a2548d38d05f11e1176164705a39021c923174478f3d82f6c2c8e0b470fe38389c92321fdd0f3883672a08f08633bc3879ec17b60b47055393e1e12865d1cbbc3d8e1c876a0b7911139ae1af70f0ddb1b909c232d70f43b50b37821fca70f16ed3c3e58e1e19125b93105b8cadabb0f0c890431821ec14f6167b05ed830ec14761e7b066382e9c15760d27046387a9c3f4617dd0fee8250c17ea0df5354385a74151a245106e45aa1e101a74d1063a9721aa50f0c010644859a42f425c879f1c87d341a614c878bf287ffc2f2e09b734439421cb10f080b057f5a21e2fca1fff06e282bfaa10f1fff278382bfa810f0c010644879c417822950a783c7ffc888a0b2f2d83830fcf60f09ed210356c1e16ea7c070ff287ffc3df20ccf0fff85e341b7e16ed2d039e264cb860ca30b518256c1ab60b5b048582c2c3e16091b0fad88bac1a560c9b04f591e2c145956078600832241bb61e7b34425681e3ffe0dbf0b769970cf6f2404339a55081e11c25e0abe03c7ffc1b7e6c078b7691a6a980f09d11dd487cc2a80f1fff3203d78f41b7d440784fa8b79418ea174d13075201e18020c3d2f628333415060c7536958336418fa1f411b8a9b80c1b327ad4bdfdc5f942da6085904b29696c748a1fd104188342c5e020b0b06e987cac520155fbb2ba9096c748a51a107058342cc6aa2b1f048582c2c1336095b0bcd90bd2ddf70a91044653bee1bda1eed0fef55beed1f61fe5357d879542d5a6dfcb57dc2cb4f6f61fe52f3d87afac5f746a1061d820eca4f55cfbbf2d85b4ad9f71fe529199f9eae9f7404523508a80418767eb50fa39c2aad1f71fe538229fdeae1f7176313c08270c17867528bfbdc2cb48ef55f7ba07685f92def708010f519832cc79645cb06c051deec2f67b7b8606919eab6f717cb04158242c3e160a2b0b958246c3eb60c5b306589f129af73e6b0f8c82c642e322d8514828242c57822a68a4bdc326418263e311f35585eefcf616ed0b9f5f9ee3fca5e7babba9eed418761f47299582154dc95467b8ff29fad4ca6a474b061d82154a4f71f4716639c2aa84f70c3d0b2e85f741c4e0d2705ed830ec178e17c70f9387d1c3d5a705aa43dc5f34c2b63a44a83dc22242fca1fe5384d82fcc1b2a0a550f2a8a8042cce1e6704b382d9c17b6) (ReplayFast.packedGroup 6 0x83b33629211285df64ef10a6933bc19da720aa677d41ec7a3264172df3593be3fca1f450fe2836bcef52507b3d7e8f464aa3a641735f35fdbe139a77a90bf2941ec1b8a5be715008259c8f8a4044adb7dc43c197d6b6f8be89ed9cbc15736f8ff282dd49ade796f0fff822fc805e0afea6b7c303410da1fe53897965bcf2df09e93af3565be3fca1fff31578215418aa1e9505ca9c85c9cde4ab7057f539be2fca1fe50fff85f143f8a0aff047787ebc17264eaf045d832ec15760bdb0fed830ec13f60bfb05038331c138e1f27040387d1c101a689b29d782cbc12ca085926d7925ec1c160d0b2dbd8242c161609d90b4585eac11327a9b057054ebe187a09d12af39201c18fa0cfd2203536be10020c010fff85ae410b21fd924bd96dec13b20d19058c82264199e0d810b9c82484c3894eaf8bf287ffc6dce4c07066782cbc3f860965042c935ec92f65b7ab157c7ffc15fe47cf0fff954bce65e08bb055d82f6c18760dbf0f3d829ec2dda65c331a89693c8086095b06ad823bc3f5e090b05859efcc175617eb050d8246c1936717cb997c30043e6208b1329782b443cf61f4105ed82f04d5f9552f8fff93f3aca5f0c01064487cc411621ed105688e8e2e25f0ddb0bed82f6c3fb608bb043d85eec8f9e1fe53af39b0bc10aa0c890ff285f143e6208b1170c87b4415a20e292e17c2fc41a116c2f8ff287ffc2e121f09349387be4990e0ccf06df9653415fd702f858c8329456560b38a017c3034849e16433be799f3a9f9f4c8732035df3e3ffe4f07320359f3ef79e47cf8b7487f92f79f7f4f2ba785c243e1217710fd885f943ffe7c072d279a49c3f5e5f0f115e830ec117654070fa382f6c1b7e1e7b0b768284cc6a240431ae59970cbbe671d904778256c1ab60b5b05c98242c16161f0b05d58246c2d361eab05f58306c3db60c6b04f595e6c145a71973abe87b5413b20b050fd68abac154a0c9cbfa7c5f94142a0d153b279ad3cae9f087b053d82f6c18760ddb2f875ad3e3ffe17090f8485dc4d24e5f0f115e830ec11760bdb06df879ec2dda635120219970c11de095b06ad82e4c12160b0b05d58246c3d56493505225d93e3ffe1faf2d27821ec41026e8cad27c5c243e120d7104b89a49c79ce5606a127ce2c43fca1fff0be287f1411de1faf0b2185f942da61fff05c992a3cc71e628f0b5282a941b7e63852f1e85bb4962e095b38ec8d81c7a82090b06e9828b413b60aa33e6858e3e107a16d3243d93264abf63a453dfd8382c2e160c8b048587c2c1516092b04358266c3f36095b071587c6c2ea60bd9060987f8cfd36173d06e98208c3e461e62a547c5f941a2a4c753147c7ffc1b7e773d31c2978f42dda095b06ad82d6cbbe6090b058587c2c12361eab04f5924d4145a757d04ec57c3e15760d7b0600832243e62728d373451c3e961e5d0f06ef85d5ce61d4b0fae878213ae61f6d0f0ff29743c16fe1ee92c875743ef21e17e4b687c3224139217e50bcf8202c2c864876bc87c202c921d590fb3ba82e0cebcd490f8b2197ddae21f1fe5061e87b4c3ffe0d430fa18230c19861f3304598315c2f6e168f044f8237c3dfe1f3d0b5e87f4c3efe09e936075703e9c7227f8b607c7f9410c658f7280782954cbce7853061d87d1c2d4e094323b35403e2f7e50f3237b85f941bfe080b2973830042e121f090fd885bb4cb8635cb06ad82c2c3d561e6b05f5997dc3e82548d05788371c3fb6648cb2fbc30041a6a0d7105e0879c418de098d050982b1c2d8e1ec705ed87f6c14761e7b04938289cf64d46f786448376c2fb6083b05ed87f6c1876087b05638371c1af617090f849e3dc1b921669063485b32f1ef688d0644563de2c860dfeb47bc376cc8821fe50b8487c24f70e1e55349357dde19121fe50f699f9dc1c3a091d068e87adc3e1e0d5f0419838ccd2ee0e270493945dc17b61fdb06ed8271c174e16c706d387ba492667bd2b4bbc7f9413ba09550f6e545de1c4e0bdb06ed9acd2fcef667705aa824dc101e0bef248b9645accef0801041e921dc17d217e904fb82a3c1b1e62778bf2823e41b8a09d90be5830ac1216088b0fad85d6c1a1e16ed343bcbb2c2da54877a7db82094142e0c3705fb837bc922e79170ff253edeb76e0b17069b85fbc3fca1ee9308b56ede429a6bb78ff2936dc3cae16770bc78267cf22e7ab50f7487f929b6f0c890ff287b4cdd2e0d25059285c943e4a0e17041b828dc2fee0c9f04a485d241866093304f48e2c4d56d66b78b2e87ed413ba5fb504fa5aade3fc272b6a55bc2fb4cf9572b7860087f94187a6fd70f2a821543df216f90fe78247ce46e65373e9b82f6c1bb60c870f9387d04b36a7b37063e824d413ea17a10fd083514bc7a16ed319b5ecde187a08830b81978f42dda0b45319bde1f4897a0d6ebe9bc7aec10f616fb0b8385e9c86ae1f08b29bc30f41a6a0b9105fa827d4e32e1f7d3b1b82f6c2e0e17a73a969355ca70e1eaebb1bc7c9c8c6e76d70698518de5e6216c70fa687f6c124e17dcb91bc2d1c2e8e08c705ed87f6c14760ddb04dd859ec3e121709241b835c43d5e53872f1e520de18020b710fa087fe413e20d6f0b76912f2dfaf1fe52fab82954123e17c50fe2835bc3d5e65970600830f4e5ae0bf504fa9c65c3efa7ed705ed822ec3d76087b07139b9a43e6217dd05c88368416e20d090bb69cf22fdaf0ddb3cb382e44dcd276d7865d85aec3fb60a3b0b6382c9c131a1e4d0bee5cb5e18020c3d069a824d494da0bdb06ed8281c3e4e1f41063e966d4124217fd044182c0c879216ed0b3c9efccbe7a1fceafabc247c8aae0bdb045d87aec10f616fb0b8382d1c2f4e7aa1373487c241722435785b89355c126a1f133b495355e187a0bf538cb970ec678d455786008376c177609fb05038321c3e4e0c672a2b87d041a6a0b913734832ec15761fdb061d85b1c14f61f470b848b79413ea371504c687ed4129a789d262bc594cf4060bf0aa2bc30f4124243972cda92e5c13ea0935063e85ff4110617030581859e4168a16ed0fe7835bcf7e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4418ff282adc1a121fc50be2829ec17ae1fd7061d82aec9a6a16ed248f82acccb863b6b2a7e8275b20835e3d055b78106fa3e804124bc9d3eb0083083706fb82fbdce01df818ff287ffc11ce0e170bcb9f47c13d274fadbc0c20043fca1fff05bc859543caa0995042aaf60419020a8104088239c1c2e17970ff285be42eae17e506e28590dfb026bb7054b7f606181a7a4adec0c3004191217e50ff2830f43ffece8105d88232419920ad7049b836dc3f02164906bb837142c861ef957408303487ce3c19063d829ec2cf61fdb061d828ec3e761e47055d8231c3ca20d310fa6972a35d036bb7045b73a061002083d5040b1a0417d217e904278590cc4edc6818fffa6a043f2eba818b8fb6a0616beaf00cd40c3004191217e50ff2b22041a220b110b6485c5c3c9247330b4b85be43df20d310ff382f9c197616bb0fe187f6c14761f57041382c9c1b8a16430fee8265c1b3a16ed05599162c3faa1f19396a72207ce020bef684091c3c18bdd08186068b8142d727a4ad040c20043ffe16810f408339c106e09b736f3825db5e0317e50fff9a21cb10e1fff057f8590cee3de7018600832242fca1fe50f69a48041c3a091d068e835243e92083f590082cb4fcbe0e2704938349c164e0bdb0fed830ec14760ddb05dd8271c3e760a7b0b5da280594020c0d04f482dfc1b8a16435700b840410aa17c5045887cc46dce1e510fe082b44178266b72e177840618021f090b8488af4b6ce1f4106b885ebca70e09bed700c7f94c13e451f7d0087c242e1222bd0f7c85be4119e55df06977e8063fca0855052a85f143ede603f226a72806e61e1f3ec500c5f9410160b7ed900c5ab4a2ee7e5ec900c32243da640df069282c942e4a1f2504a485d2418660933040f910fc139a940123af8287b28031fe50606827a42fca1fe50ff09f9fc3e8a0855052a85f143f8a179f06b787abc10161643307f82004180217e50b698247c14264eff2f7f82f6c1bb60cc70fa08203412420ad1063a85bb4ee7a52d517869efcce3b20d8105ce8256c89fa0835053885b0412160dd3153e82764e5aa0b6504c29b912bdff1fc707139837a9dff0c010bf282e0489fe1fcf042c90bfc11623a6504488793c3f86702ea17fc22ec15760bdb061d8376c17760a7b213d970ba89ff4c073c4e951ac174608bb066c82f6c13f560ff860087ec4b6fe0bc10458832ec2d761fdb051d8209c164e60deadbfd0dfc3f9e4c07065d87f6c13760b70a1bfc2164b2fe1e4f05b887aec13760bdb0fed8376c197636e6acbfc2c6413b21fcb2dbd82c2c18261eab355e5f9fe2fca1fe528df879542df21ef90fe78793c2f3e080b0bf285e7c2c860dc52a3f87c2418f60a7b0fed830ec104e50deaa3fc7ec4b77e0d71048f87abc14266abd0b5587aac13560dab048582c2c3e16088b048d87d6c10b60b2b054d91e2ab77f0c0122df82d1c2e8e1f4705ed87f6c18760ddb0f9d82aec3e821e510568834c28b7f70df061d820ec14f60947248c85c22a37f0c013f1f97cfc18760abb06138349c11621f3105689e2fc3e820ddb05ed87aec10f617070b2382d1c2f4e1f09061e8367416e2697726ab87d34f80578bf860082f043f821f090b3d828ec118e09f50fa6990fabe7f0c01041d87eec14f60dfb0b4387d1c114e0a67344d87c242e1222bd045d832ec17b61fdb06638271c174e08270406984fca91a1f410610836745bca66b7262b584fe187a08632bfe5f8fe187a4c073c4e822ec19760abb0b5d82e8c17b61fdb061d828ec1bb61f27041387d1c164e689b063e833f413ea174d321fc3674d2ed443f8bf29a0fc1016179eb41fc5f942f3e164306e29237ac07f08010bf29c3ec10b209650fcd8216c18b6090b058587c2c1456172b0fb58246c3eb61e6b0575820acc19656df04ec83304ded555df8fe18bbe4e1f61f9b042d8316c12160b0b0f85828ac2e561f6b0f3582bac105646df2b6fc5e343fea6cdea36fc2004111217e50660832441b020c492e9485c842eca453504ec5b37e1002083d0b8687b041b025e3d0b90828d416fa09d8a46fd78f4123d70df86139437e1a4e60df86ce87f7281bf615f33af9dd7c3fca09e93d8f5dd7e3fca09e9362f59d7e92f27b5ea3afc3184e61d7b5fb62f9d97c2c86701ea5afc30043fca0c3d0fff8335415aa17ef06af85d7c1882085f0f749a3143fca751f0ff0879547d71715f950082cb4fd69615f8bf28202ceb3d7e5f864487b4c1c3a091d34bb5d97e2ffe0bdf06ff9097a8cbf0c3d0f698230c1586789d0b975c97e167e525f84708790c9815425f8ff2827a4a8be6c5f8ff09d79c1706645eaa2fd959c167d645f8ff285ab480be1e5504ca821542df250cb33ba9e92a80bf1fe1060087f9463026775061d820ec1b761fbb053d87d1c1bea0bf5282e9016cde7a17c535d383424416e0c2105b85d67e3fca0bf315dc8336c3e16170b058d837fc2ffe0bdf04f489fe4dd3e23c5059f5ba7e2d5a569f0ff0992aaad3f1fe5042a9c32a8d3f1fff04f385b5c2fee1f0f06478263c3f1e6d1f06279947c143a0a0ea64fc32243da60cbb0b5d87f6c14760827059387f7414e60d2906ce5827e1916224531aa5fc7e18020c8906d882ec41611771f8bc68eea4e6dd671f8fff9adbc187d7b1fae0793beca0f56b1f840082a04ca3e0896a98fc20043d02651f059b5f47e181a470eae8fd947c109d6d1f86278590cad2d751f842f9a314ab55651f85ba9447a8a3f1f4b2e7d82a2c15b62bb8a48fc27443e5a1f30a88fc20042fca1fe5041e87ffc10160a433d83837a417d217e90ff48206415ce1ee7046b82b5c13ee0df70ffb85c3c111e0a8f0b478363c171e170104f48e2c42fca32ad220b5c07efcce7feea80fc217419e2096ca00fc5f44e3e57fef8ff28225c1c7e173705078217c1a7e081f064b87fbc3dd217d10bf2823e42fca1fe53d77879542df21ef9051782d3c1b8a77a90fff941ec7a32641732e196534f526095b05ad8303412161f0b0fad8276c13d657e705165ebbefede42ef15008259c1876) (ReplayFast.packedGroup 6 0xb5114688c7ffd1342175eda88e54443cfeb260ca88c7ffd8a22daa106db714463ffed911061f85fc4ffddd9118ff2830f43da61fff255bb904411661f3d0b5e87dfc143a1ee90ff0a0984165ac2617650837359c2216ed0bdf738463fca40430bdf9e264cb86095b06ad82d6c2eb6090b058587c2c11160bab0bf58286c12361f5b064d87b6c18d60c2b56089a3ddf4420c3b357987be42df20acf63d085cbb58231fe50be287f1419de0c6f05c9a378484f9e411f55085f943fca1fff067f85c7c2c86ff2106769010c1b7e65c33c4c92c5cd80e641704ad8356c16b6175b048582c2c3e16088b0b7487f8417960a2b0b95832ac17561f6b0bf58286c12361f5b04ed82e2c1b960d2b0f5582bac17d60c1b064d87b6c18d609eb0615a178410aa17c50fe2823bc3f5e0b9346f082764a9bafce0c6f0c20042fca08993abe8360416421f21229d9ea6b0bc31fe50fffaa7843df250872ca68333b53c308010444820f43ffea6e104ecbf3843f32172162308230415820cc10f60a438411de1e59213e85cf41026289f0fd68917c2f920c9cd370c2004107a16c1056c8360416421f215170832642e7a099306b6892a440f608a316e48b06b45c31fff0fd7827e51ac1fce18400822242fca083d0b6987ffc13b21f990b90b118411820ac1066087b0521c208ef0f2c909f42e7a0813144f87b0c3f5a0dd3064e82d9418520a94c870c22242fca083d0fff85a1526c2173d2de28296418060b2f05ec8798c48befb61051c9196c102a1ea505168c63cf511fb61860087ffc199e45f3651087d0418760cd104f8831d416760860c9b0c20f42da61fff051e8a27ce5aa0b590f618d8841ba60a6325f3828b31ac308010ff2820f43ffe0d190b6082b641b020921059087c84fa5608ef4b30829f412fa1f19259a8333c174aa161403082cbb42c30c010ff287b4c19ca45f31413b28843e820c3b06b88221c10ce0a85043987c4b2cc3083d0b6987ffc2e7a099904c99f9d41ada24a90426833cc14c63a7b307e828b364c30d7f041f8365c2d6e0d1f763070986105aa6a0c130de79cb6ddfc61840791a7b78c30a1d4a10b5a84e2f1ec618fff87add79420a7ec630c33b5fe41f461ca3082dd5a8c3401f338f651862eae469f06bbae18388c3080106c08a61415c1b8618fff82dfc15fee8618bcf9fed4ecbdc861a5afb9c0310c31fff061f8217c1c7e083f0b9b834fd4741c0618b2bab68300c3178d0bf285b4c3ffe0a2d0ffa9832c3cc616a315e08374c3faa6a3506d285eccddf5c7a18fe197dec2da60dd30b518798c138636bad5d0c7f94803e0e3f040f820fc112e09e961d0941eb4743920161d0c33b4840e0a3f0bf885f94e4be080b380f6b68618021fff04a0835043f2e0a5706abae68419daf9a105ba9007bf3430a1d064b6e6873342ff21064b6668611c25e0b05768265b9343a1a144d0c7c5c1a6e0adf04ef8217c143a4b5ed0d0e9a8419620ce7041b85adc2f6e0a77059b8287528421fe50f7493e6dad43083b061d8259ce2bda6a18644aa284aa3aaaa10564b6a8610ee9aa18b9bbaa86143aff20d550e8a84192e0e3f069f820fc167ee70174509c07b4543c4a16e50879fc1afebca1850eb9c03b943eca10676a9c83d9431fe5061ea8c85fe421f3d0b5e87ba418c20b2d5e10af48389430c890f648595c16ae0a1d0630bff03d1430ced4b906a2862fca080b06bb87d5cff6aa32149909857bc1431fff064785d7d7e420afeff90c31852841bf218bf28202caa3acf210630bac839e4317e50fff833b41b7e0dc52e4665c862fca0bc5274c69c877642651f1e8c88534b919bb21bfda82874a4bd9b2185768247bd643671f05bab2c863ffe1f7f067f829fdff820c3ec990c79fc1afee700d190c7ffc2e3e0a9f06cfa01037a4368f70ff29827dec421e550b7c87be42e5e0acf06ff85f942c860dc52cbabe884e1f62ef9061d87e6c10b60c5b06938242c16161f0b0fee85f741456172b0fb585bac3eb60aeb041582c74173a46df31649bdec3fe9f6218bf2837fc2c860dc57d10830ed9442f2210b977e88610c60a7b0fa385a9c3e12fc210b847288615760d7b1c3e7c886d5e6603f3997830ec19de08bb053d88e04c769fc2184a193d9b78431fe50fa2821543d2a17c53b2f833bcc13e1643301f9197b28430c3d0f6987ffdff821f630b998255c16ae0a770f3b82e3c3d3e16df0b7f822f43d7a17d30519833fc3fca1ee938f37ff063ffe172d73e082094142e0917061b827dc13de0b1f24bc9b79c173de7c18ff2820f43ffeb3c1069e82cf43cae0d570b3b8267c11fe09e936f382ffb6783083d0fffab7041c7a093d042b8295c3f6e0c9f0bbf827fc92f26de6d6e0c5f943ffeeac105f98202c162a0c9515dc87d6c1216092b54e08385c1a2e0a37402085c7b5383c6c140e0835dc109e497906efa87043eae765ed0e0c2044fa3e62fac0e0c213c1aee0ddf0fab9f47c3fca1ef97b60825dd2401f6c184008222418220e11054b8f1141bcdc6c18fff85e5c3f2e09b706db8223db501eac18bf2ade0411f20c01064487f943ffef9410f2083444162217110f8885b243f2e17810520879241692b0c1062a87f943f8a17c50598822ec19760abb05ed87f6c18760bbb04e3826ec14f6511705b8970bb61831fe50f74b0304166272033d997030616627203045d832ec157616bb05ed87f6c18760a3b05dd826ec3df608070f838791c104e0da7053d87d1c188e0b270f8485c243fba17dd4ea087f9416e24c9f280c835549092dd41044287914f689dd41be66830f33a831fe5061e82fd41bea176d045a82dc4993e501905f882ff41aaa1e4504427e5063ffedf8164a0826dc1b6e088f5d407250618020c897020836c4176217b1066482b5c126e16494f20822dcba1e0d76cf20c7f94181a09e906bb87f958c820a5515008599c17b6087b3f8f719062fca17d106e28590d20820dcd6a2082adc3da643e71532831ec14f60b1d0fed830ec2dda1f07041382aec9a6a65c3280c9247c14e609d7064292bf417ad)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1fff659087f84187d85d18600b27441a82171756d08790dd5420c96e4e8c5f9563a2f1d18b6fb9b4363a317e5061ea7b443f7a1f630b7f823e5f6a21e437550834fb3da338b145687bb462fca1fff04088239c2dce1797062b8255dcda308f9456869b462fca08f96fa861b462fca1e7f047c87ffc172e1eb7053f835fd15a382d10b878257c1abe167f04bfbed443c86b260c168c200559a2098105478363c80eafb50d668c20f5c9a20d3d0f6fb9a44127e651f05ff793461002d8d105408215df6a216430bab763463fca083d7068838f4193e0cdf0f74a4344ca3e09fec868ef184147de0d1cfa8bfd45bea21e4363a87fd4610021e816fa8c790df6a19f518400bdd443d02fb510b21825dbeea38d1153a88a1c4d4720a1d490069d47f6a2c7518bf2aed441bbdfb51d5a8bad4376a30dc50bf28202da521eb518be8bcd4356a30c890f6487b9d80c1f3518bf2b65441016089515dc87d6c19b6090b0f8585f2c2e160d776aa882dd4109e5e0b33e29af244789d5518fff82bfc826ab951058b8365c18aeec50dca8c2dfdd0c1d951840087ffd82a21681071b85adc136e17b770a8baa84166de15185ba9af24bc15c1518600832243ffe965105a082b2415ae0db7043ba6a8416ea401f057682adb2ca31ed30fffa29443e66168f0fbfaa9441c7e16ad2879a014354a30b7576c89007b14a3e2510b878357d64c2651f05bf789463ffea4514028b71443feeaf91044777146d10e46b356287b147d5420896d628e514510c2651f6a30833b53642765eca28c2dd4429ae860d228c7ffc139a51674828aa144ce3e0cad7050822fb50a316ad0556b4145a8c255d523e474147934217dec828c7ffc111e5d1f0b568303b00a31fff47c8aee443fee088f0b47abe46ba3eeaa1060763e4610021fff04408385c162e1797062ba6644ca3eeaa1358f6ee4797220e370bf782b7da5229990e5c8c7ffd47220ced7a30aca45a5220a1d04db68e47bb2217b704bb9947dfe42b290eec8f4a441bfead90f6c8c2bb42f7dad91d348825ddab220de95ac8c5b9df8c1d5918fffa66441c2e0df705f785c7c1b3ef4614d90b5a4333231fff4d4887f9413d20bdf60c882e3c2dbef461067683184dccdc1918400bba4419020a817a30b9a44cf89ee9186efbda44109ec3a122b37da4616ea084f6b48f218419daf460f348c2dd5d541a69184e69459d75220de97e306ea463e5a1fff4d48c223c16be175f338fbd18416ea8c60d948d4c7da52308010ff2820f43ffead1105aa85d543eaa08d5049b82fbc12be0b5f046f85b7c12021f0104f4bb44416ea1f2d33ec87f948fb21fcd062f83384802e2e050f7c8253c2cbec091225e821646cd65544e048fdc4414260ad304ad8356c12160b0b065587aac64365b6cfb88c2224a42e93110fad8236c12160b0b0525837ac1036095b04a58334c2d26b3110544833c44a91b3118fff83274bc6993118b699a1dc1ba6095b0b498242c3c9617eb280f829b3da23eaa10fcf6b446ca3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xde90f7382b5c13ee088f0b4782e3dcda1e6318fffab0c4104a0a17048b830dc17ee09ef06f78347c163e1f1f044f85a7c3d3e82310ff798f9cf792401ec118c2e7c2c861fe5050e87ba5ad424a16d618e1f4419dab5910644a10c43d9217170b2bab6842c861f56c218c7ffde062093706db87edc2cee0a1d0b9b8790c803df0318bf287ffd37a2c0310fb1b9b4411fdc0318bf287ffd9fa2177f05af823e5f6a21643057f73f462fcaf1d1050ea9f44147e0d3f1c38aae834fa3651f0bffa7b430fa30c3d7768acf442f7a9bd186a18237c3dfe17e5047c963ddf6a1b3d1c9e887c3d0da193d1fe30830043ffeadd105a0824dc1b6e1fb70b3ba9b453541add18fffa17442efe08ff05af85d7d4da2) (ReplayFast.packedGroup 0 0xbf287ffdcc62))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124)) (b4 : f 4 = true) (b20 : f 20 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 87, 90, 113, 145, 153, 168, 207, 212, 248] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 41 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 248).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h41, h87, h90, h113, h145, h153, h168, h207, h212, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b20 b43 b45 b56 b72 b76 b84 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
