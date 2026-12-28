import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(23,false,true),(59,false,true),(59,true,false),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(23,false,false),(59,false,true),(59,true,false),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(55,true,true),(23,false,false),(59,false,true),(59,true,false),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(55,true,false),(23,false,false),(59,false,true),(59,true,false),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H2 := by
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
  (∀ z ∈ ([(11,true,true),(55,true,true),(23,false,false),(59,false,true),(59,true,false),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(55,true,true),(23,false,false),(59,false,true),(59,true,false),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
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

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 2)) (.fork (leaf 130) (.fork (leaf 469803011) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339658901) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 100615985504407) (.fork (leaf 100615985488007) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 31337759301641))) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540137479))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 130303739125925) (leaf 103915460059277))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322573477))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57729259986953) (.fork (leaf 57730333810761) (leaf 57729796874249))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 130306155323533)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 119311307415701)) (.fork (leaf 134705007206597) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 135804116164807))) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509769) (leaf 136904298930391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946225) (leaf 62129856913489))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 62129454063665))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4489613) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4424145) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4506065) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4407799) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 94567664025616) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97) (leaf 738238467)) (.fork (leaf 20341569134595) (.fork (leaf 81923079708803) (leaf 40134926016521)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 1155085) (leaf 81000834017446539126980612))) (.fork (leaf 9346855575561) (.fork (leaf 86321931657349) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 47832446984199) (leaf 87421443301511)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 122606218076311)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 135801968320663) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184537) (leaf 1548349))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 57729259970569) (leaf 52232104534087))) (.fork (leaf 51132995625029) (.fork (leaf 134705007206549) (leaf 134704470204565)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 136903762043033) (leaf 123709622493337))) (.fork (leaf 123709622395033) (.fork (leaf 140202699579551) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 146893563953245979992965286)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 8389615731)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 16980599003) (leaf 4227417))) (.fork (leaf 4276583) (.fork (leaf 4596271) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4571543) (leaf 4456857))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4440491)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4407763) (leaf 4587991))) (.fork (leaf 4407783) (.fork (leaf 4456951) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 83572547584016) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 5 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 84 ||| neg 87 ||| neg 88 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 84 ||| neg 87 ||| neg 88 ||| neg 96) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (neg 84 ||| neg 87 ||| neg 88 ||| neg 96)) (b84 : f 84 = true) (b87 : f 87 = true) (b88 : f 88 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [169, 175, 177, 193] := by
    by_contra hno
    have : (neg 84 ||| neg 87 ||| neg 88 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 169 : Nat) ||| 2 ^ 175 ||| 2 ^ 177 ||| 2 ^ 193).testBit k = false
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h177 : (2 ^ 177 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h169, h175, h177, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 177/2=88 by decide, show 177%2=1 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (23, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b84 b87 b88 b96


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e0fee83f740fb837ba0bdd80f7077741bba05dc19ddc13b803ba1edd076e036e86b760adc02dd0e6e8337013778237003743eba0f5c075d0daec16b806ba1d5d06ae02aee095c015d0f2e8397019761a5c0a5d012e871703177c08b810ba005d0fce07ce81e761b9c0b9d01ce87670367702ce0cce8267403383d3b074e034e86a741538053bc3938193a049d044e004e87c760f1c071d0d8e82c700c770e8e068e814741238023b0f0e070e818743438143bf010e0e0e830740838103a001d87fb03fb40fda1bec0bedc07d83bda0ded02f60cf6827b601ec1eed077681bb06bb782bb00bb439da0cec04ed0476c01d83eda0f6d03b60db6e0b6c036d0eb6835b015b6196c096d00b6879b039b7c0cd834da0a6d01360e36831b6046c086d003687eb03eb703d60dd682eb407583b5b06d602d6866b41358035bc3d581d5a06ad0d56055680ab61cac0cad0256822b002b70f96079681cb43658165b01960e96834b40a58125bf804b078b41c5a062c1a2d0516c0458385a0c2d02160416e002c1fcd07e681f306f34179b01e60ee6837340b98339bc1398039a1ecd0766036686b360acc02cd0e668333013370466006687d341e980e9b0da605a680d343a981a9be054c094d00a68793039340c9b0d260526809343898189b811302134009a1f8c0f8d81e306e34171a038c1d8de0d8c058d0cc68263006343d1b0746034686a341518051b872303234091a088c008d87c303c340e1a1b0c0b0df80c3074341a1a050c090d0086c3c181c1a060d0d060506e020c1c0d0606810302034001b0ffa07fa81fd437e817ebc07e83bea0df502fa0cfa827d601f41ef5077a81bd06bd7057a017a873d419e809eb047a007a87dd41ee80eebe1b740b7501ba875d035d40aeb0cba04ba805d43ce81ceb819d069d414ea02741c75831d011d410ea00741fb5e0fb407b50dda82ed00ed43b6b06da02da866d41368036b87ad03ad40d6a1ab40ab580ad072d4196a04b408b5fe00b41f35079a81cd06cd4166b019a0e9a834d40a68126b804d078d41c6a06341a35051ac0468386a0c35021a041af001a0fea83f540fa837aa0bd580f5077541baa05d419d5c13a803aa1ed5076a036ac35a815aa02d50e6a066af81350235401aa1f540f5503aac36a816aa03550eaa06aae0554095500aa87950395606541a55052a80950715783150115410aa00541f9507cac0f28372a0b9501ca0ecae0d9405950cca8265006561e940e95034a86a502a57e02941c95064a812502254012b0f8a078a81c543628162b80c5074541a2a05140915008ac3c281c2a06150d0a050af010a0e0a830540828102a001587f903f940fca1be40be5c07c83bca0de502f20cf2c13c803ca1ee507720372f86b902b9405ca1ce40ce50272c11c801ca1f6507b203b2e1b640b6501b28759035960564196504b280590799783990199434ca0a6402650e32c18c808ca086500320fd2e0fa407a50dd282e900e961da40da502d2866902697f00d20f5283a940d48354a0aa580a907294194a04a408a5c01483e4a0f2503920d9282c9603241d2506928149024978049078941c4a06241a250512c0448384a0c2502120412e00241fc507e281f106f160bc403c50ee2837101717c3388138a01c50f62076281b161ac40ac5016287310331702620462803143e881e8b03a20da282d1406883a8bc1a880a8a094500a20f228391606441a450522809107117062202228211400883f0b07c203c286e141708070bf0ec206c2816143308130a018587a103a140d0a1a840a85c0508390a0c8502420442c01083e0a0f0503820d82f05820182874141a080a0a09058041078141c0a06041a05c1408040a1c0506020202c1008000a1ff907fc03fcf86fe02fe407f21df80df902fcc33f013f201f90f7c077ce06f81af9057c80be073e60cf804f9047c803e07de783de01de436f20b7803790ebcc1af00af2197904bc00bce1e780e79033c869e029e602781c79063c811e021e7fc00f03f720fb903dc0ddc82ee603b81db906dc816e066e704dc00dc87ae41d700d721ab982ae00ae439720cb804b9e08b800b90f9c83ce01ce43673059c019c874e41a700a73824e004e43c720e380639868e028e404721c380c39f021c041c800e43fb01fb207d986f602f6407b21dd80dd9c0bb033b209d900ec0f6cc1db00db21ad9056c016cf0e6c066c8136411b001b21f5983d601d6436b20b580359c3ab01ab2055904ac00acc3cb01cb206590d2c052cfc04b038b20c59022c042c801661f980f9903cc86e602e6701cc0ecc836640b3033320999806607a641d3206981a99e0a9802990e4c8326012641133004c0f8c83c640e30363382c600c643a320d1805198246004643c320e180619f0d0c050c808643830183204198206000643fd20fe807e9c37d017d203e90ef406f4c0bd033d209e900f40f74f0774037486ba415d005d21ce9833a013a411d200e81f69c1ed00ed21b6905b401b4c3ad01ad205690cb404b4fe01681e690734819a069a414d301340e34831a408d010d3801a07ea41f5207a81ba905d4c07503b520da902d40cd4f04d400d487aa41d500d521aa982aa00aa439520ca804a9c115001521f2907940394c3650165203290e940694f814a024a402521e280e290314c3450145202290e140614e04280829001487f203f2607c81bc905e480f207727837201724339209c801c90f64c1d900d921ac905640164e1cc80cc902648232003261f480f4903a486d202d27e03481d4906a481520252402930f2407248192434901493809207124189204480849801207e241f1207881b89e0b8803890ec4836201624331304c400c487a241d100d1386a202a2405121c880c8981220222401121f080f09f03840d8482c2406103a120d0981420242402121e080e09c0c1034120a0901040e04c18100812080900040ff8f07f803f886fc417e007e21df1837c017c433e209f001f1c3de01de206f10d780578c05e039e20cf102780478ff00780fb883dc40ee036e20b7180dc075c41ae205701971c12e002e21e7107380338869c60a7002710e38831c011c7821c001c43f620fb007b10dd8c176007621db106d802d8e19b009b100d887ac03ac606b01ab1055880ac072c7c1960096208b100580f9883cc607301b31059880cc074c706980298824c402603c6307180318868c414600463c3860186204310418001887f460fd007d10de882f400f470ee806e88174433a013a300e80f6883b440da035a3f056801688734419a009a208d1803407d441ea207501b51c16a006a21d5106a802a88254601501e51072881940694782940094438a20c5004510428c00a03f220f9103c80dc8e0b9003910ec88364016461990099100c887a403a47c0d2035220a9101480e488324604900891004887c403c4703880d8882c4406203a23068802888244402203c23c1c200c221a1105080108870460c1004110408800407f8707f003f086f8417c007c30ef006f08178433c013c3f807807b841dc206e01ae10570c05c039c20ce102700470e00e01f6107b081d806d8416c301b00eb0835840ac032c3c12c002c21e6107300330869860a6002610e308318011870430003087e841f400f430dd005d080e843b401b43e05a019a104d0806807a841d4303500d5082a8405403943832801284114200a01f2183c801c8436420b200321e1d200d2102908248004843c4307100310868841440044387080308408420820002187f003f040f821bc00bc1f80f0077041b8205c019c104e0c03803d820ec103600d60e0ac002c10e6083300130608c000c10fa083d001d0786d002d0406821d400d4102a0c128002821e4107200320e1a400a41012087100310604400841002087e003e07c0f0037020b8101c00ec0836060580198104c0806007a070740034086a04150005030e4006408120411000103c3e001e0207010d80058080c061d000d0102808240004070f000700818043400140301000e008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82306118578a41931dcd04664fd2613320d3897a4c34e43c961faa93a4c5e342e3d3b4984ce830a256931ee70bbe4cd2610960c1a91a4cf1443fc53d498615826225a931eb91e98895261786177c9ca4c59ec11cd29498ece8c342629308090fc4824cc18a20d310bbd87dec17761fbb0bfd8341c1a4e17170f9385bd45802170d0686856442b3a28910614855cc19ba38a099c4c30042e2e089705dd831ec2ef6087b14c4c2cc463131e910ba0486261386177c9f44c2f745d13175d06144da263f12093306328299465130c290ab98f226140e097b054b4d226177617169244c228413013889857987aca5113094706a382eec3f7617fb0b8b82b1c46822a709584c24a4182933098bc487f6c18761e4b0ba5858ac3f9609890f14830c2421308011cd0826025c13080711a04d8263f76157a9304c76ec10f60bbb063d82d9c112e2c409604c30c43e360a4b0ee54e0267b0215ca9404c8cc4187530098fff8575c169a093697f8c55d458a21fe293f8c286c77e30a4b0f8d4afc63cc6097899f8c35943ffe1e71044e8349415e525f1863285ba273e3084b05ed4a7c6109631f184958c6c243e331b104c44fbc610021dc104e08262445a20c309578c5b04192132f1869a87bc43cea09ad1ac08306a49e30c011ef0831ec10f617410f4882cc42ef60cfb05dd859ec2e2e08e71af04f5c610021fdd059a87a842b7a1e8906ad885c610960c2a9f38cfd8411f52e718650825e26ce30c6b04dc499c668221f7a9d38c26942bb12a71960082a5264e31f5d0eee489c61a520af29e38c212c3f152c7198d887a2268e30a69060a491c6130208f10fa44a1c610960b3a9838c260415e23fb185d887d225f631eb31bd8c5d2c117527b18ac8830a277630a4b0fcd4aec63cc629b099d8c7704130123b1840082ec43f620981046a87a843ce929b18fc685f8a6363178906b2877a413d21f489b58c20041ac20ae104c04aac6107a0a031b9848ac610020a610bb08260269630d650bf48593413c21e890aba8fcc63c560d4b0f0d4dcc63c061ff29398c5d043f421f789598c30ec106223318ba587f2a7a63083d0f5c87e0c3e7125318b8e822a272631fb10fa44a4c62c9a09e113688f3442ae92e318b1c87d126c63164d1be8498c61ab615bc9d18c20f45062177d0fec87ce42d7208590ec1856e411f12831841e82f543cb2170d0bfe87ae26fa32ec117e08888457a315cb0fe58212c2e960d5b059d830ec494139d18ade8a74610960d5a98e8c35942fd209e1136888b44131126d186b285fa413c2164d041848b4659a2162a9e68c586c59a31e4b05e54d34610960aea9268c292c173538d184d187fca51a31fab049c4c34619f628910b3d856746ea308e70bee49d4618f60bfa9da8c24cc2ff60a0705dd825ec198e0b67054b82a542fba0bdd0ace890427ca31f8905748e044152a159d04e385f7412f60ce69e28c25d458a31fdb0f258586a48a317410568834c250a315bd045187f8a40a31e4b0fed4fe4616be1d910fd74de463f120933040385b1c3ece08971ef0830a417ba0ae90fae82a54632317f30ab9486463ade1d9104df4ba4613221591063749a463f120b310bbd833ec1776167b0bfd8239c67c12491863d85b1c152928918fc4824cc2ef60cfb05dd859ec2ff617170473830a42ae61f5d05ee4b44612ea09391288c246c2e96086a9488c212c18d61e6b13904f84618f608fa9708c79942ae536118600820f4172a1f9505af876742fba3c6105864d0463f761f269208c222c2ae538118fc4824cc3eba0ae90ab982a542e2e27e185dd8331a77c30c7b0fb34af863eba157299f0c30a419d20bdc9ef0c7d9c112e35e1960085f724bc3083d0f738345c2efa0c3305c1858ca5dc3083d04998788c16461d6f0ff782f643f3217250432859e411f2158705dd8211a41c31f391fb0c31ec190d2f61840085e241aca09810fa482a842bd208309eb0c5e24165217290579495862ba60c3314b0c20f43c2e0b1705dd859ec15ce0a870bbe89104187216b89130c595410193c61959087c9a58c317890f1987acc167608bb042585d2c2bb61f2b055189e862e221f489dd0c2b942d8a0993057948e862e2e3da185dd82d9a5b431fbb05d34d68617320a0492d0c75cc2ae539a18fee878cc3f163aa117e04fa863fba1e3304958bb047543084b04118308c6e0122a1841e85ff4180616329a50c2e9412f124a195c088c82714309650b744a286100234010bc4482863c96164a9f90c20043cc22d809b90c57d415e9272184dc875e276431759049c4ac863f7617669990c7eec1a8d23218fee878cc52420c231d108de043d65292186b287f743c661de30bf18208c4c431e8b0f594e8863fba1e3306118dd02444308010bc483594538209810b28879841062264105f487d225f830d650fee878cc3f16164b05a58212c3c96174b05ed87cec11b628c094e0c5e2411c23241132087d225d830d650fee878cc12560b2b0f958212c3c96174b05ed85d6c117628c195c087acc3d1637810bf18dd0618c615bc93a0c5e243ffe099f0fa44cd06488208b891a0c7e2410320a1906144d5062ff6080705dd831ec3c2e1ee71f20c91042c652e418bc48c1043c65264186b2857a412a208309920c359417d20d1106184b10658020bdc9a20c5e4c2ef92441841e8770c3d86177c9820c2acc3e9120418bc4878cc16921eb29bc0c35943d161f230ff14ae061aca168b0b3185f8a7b03084b044d4b60611c209809ac0c212c2f35258184dc825e273030bbb0bfd4a6062b7a318184c08860611b6174b05a54ba06114617f49b40c270c2d712681844b8b004550308fb040387d9c79030b3106988d2063f120bdd0bee833a42b520c289040c226c7e03084b0b8d4bc0617761dba9b80c2f6c3bc5270186b283494198a0c149980c20e42e812301860087e24107a0a590b2c85df415ce1ee70af382eec18f6097b0bbd8201c3cf60d311100c30a415a217409600c9004126534019400826024803158b05c5855ca5003164b0f2582cac3e91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x888944ac792c612b1f3b186c48256179e17c30600820f42e321f1905e782ae42fda3d158f838321c150e251585dd831ec2cf617170fb38f784162e29a49b0ac7f7411fa1e6305f14a8563fba088304ec488562b9617cb04258352c16760beb186c83052602b080104c08276418960a4b05d549f9610021fdd04c087e2c1896164b04258292c3c960bdb05d587cec13b230d9054185f8a6dcb1fdd0fc58592c1696084b0f2585d2c2f560bdb0f9d8236c1a7230d90ade827f43fc52f6584008356c11b6084b0ba58572c16960c310588826026acb08010fee8d19418620b1104c08f9963f16164b05a58212c3c96174b05ed87cec11b630d914284d1963fba15cb1bdc8212c114626309032c26041a721ec106184de9616c2098093d2c9fc418e93ba58400826043bc21f8b04258332a5b4b1fdd0f198284c3c26178494d2cfea417b931a58400835942de20cf104c08a2843f161de916924ca96130222a58fc58592c10961e4b061582cac58e128a58ab582bac414b1df905c24fc9618520b5d1c144dc96169609809392cf71410013b2584c082364127133258ef488c961ab63d451692c212c3f623d489292c3004107a09d30fe985df41ab21685051082c0a4c4b09a104c04e89613a62e309512c23b419da0bbe9112c20f42fda17dd05ee8fea4704b16c30ae185df2604b1f930bbe480961802083d049985c643e320c99044283514172631d89ee2c7e2c6d9209809ae2c24ac1656084b0f2585eac2c963ec5849c8bb1610021fdd0fac8ec842b7a3f4904c048b1610021e330fff87bc43c12098106aa879d42d5a3f458be6820b42ee60a9c93a2c7a2413120af11b4c4cd163fba17431a1c4f5162f120d5b0bad8212c3c960c2b059588112428b08db0ade4f9166d6221811f3c4d9163fba1e3304118308c17c532458638835547d313c45854a8331c3d8e0bbb0b3d8b8a419f60b309022c7d2463620af10f444de161002178906b287f743d2a09950eca82b5c3c1e0a1f0f2f8237c2fd209e1053a8306c2c36084b0f25824ac2f360bcb0fa4820c415e224858f34826b2710b0d3504c04a2162f12092b0bcd87d2418d21e690ad649c1618563b0594e88f9e2560b23051982c794413012305840087ffc162209c10b6082a7414592905854f8227c420b08010aba825d44af20d55069a8c602540b080106b285fa44ff2084b0ae58306c4da20c310aba825d4154209c106a88a2824ff317890fee87e2c12560d5b059d87d2461b23cf905e587f2c6f721e4b0ba58586c1876157504ba85f8c65f31efd0641856f279f308010bc489b4418620a51063482604138216c10aba8fcc4191127798f788260276f30d5504c04ade67d4239a10ef18a02444412d799be88aae47cf125798fee855d412ea0955049a856f27cf31fdd0fa182d0c2b792679852887d2274f3178906ad85d6c11b6084b0f2585d2c18560b2b05a587d24636236b10578832226f7315cb0fe58212c2e960b3b061d89f627b730b930ff94b6e6180231b90ba08910414b21eb898dcc3004107a17190f8c87ce26d7330d9135cca1c418353ab986a8820c255730d5b0bad8236c10961e4b0ba58572c16560b4b11104c2e6173a2138905cc82843e753f399cf8824aa5e73084b0ae54dce616c6157105d482e4415221f4c919cc20f4126616d304e9894e62ae6177d044b831ec3dcd2139846e857727c730bbb04a3822126c730b6305d482e443e992a398afd8231c128a0d450ae982822687308c30ade490e61aa21f489c1ccb024141928398bc68213412ed203984258292c167617db13eccc3643fc53bd9863d8225a57b309331ef085f7418f60b6712f082eec172629d98b8b855ca63b316d30ab9487661802083d0b8c832643e0926d98600820f43ffe0b7d048f8277c2fbe0a3f06208cda42f163158986cc35943c66168b13104bd662cba15689bacc2194152927599a44855ca76b31fb1057887d2266b31faf043285c9417b21f99054a87ce47ec216c698acc7e247432209904328f164185228290f63859ec19f626e89e2cc24cc2ff61ffb050382eec3f76097b0663827ec3e8e0a97054a822942ae616d31acc8282417b21f449accc7bb469d12599851a82bc4533309751f9887a2243331fb104c44fa662aea3f3104c44da663de20c7114504ea661aca09e90578855a4155616ab04258292c18560c4b1b5887a2241331f890499834c42ef60cfb05dd859ec2ff609670b8b87b1c11ce0c290f9282a5414ca157305ce85f743bba1eed046e4e86618ca37e9054a85c943da20d310bbd82eec3d0e08470adc8806617b21f789ff4c5fb445d12fe98f1a826026fd31ec70b3d833ec47512be98f68830a267d30d63047c48fa61662267105864b7a62f120b3b045d8212c2e9608ab0f9587d2463621fb1045449ba672520b309d74c23743bb92ae98fcc87ee265d31591058648ba64d020b751674c31ec2c4d34e9849985fec140e0bbb04bd8331c16ce0a97054a82f74114a2b6985ae855ca66d31f8914548f6a43be20c290bfd8281c1776097b06638785c152e2c01153487fb452512a698ac4891a4152a36890f228d1a617260c329234c24cc114a17050ab985b4c18653fa98499858cc146609f31dd4c2c2c2ae52ba9845487d2267530c2911d4c7b441a613da99cd482eec3bf61fed0ec44e6a63f1217fb068385c5c18522c01063287b4475530933069885ba419f61f5d0b3d855cc3d8e08a5054a4a2a6126609710f928e4a41662177b0fbd833ec17761fbb0b3d85c5c2c0e1ec716008b0a2725309910fd74a4a6171227511340484a62cb2177c9f14c25ec2bcd2e29860087e243b7617fb1514c5d0415220c289114c2a5414ca15729614c2a5417520a651c14c2e742ae528298fc487b4410ca0c290f9282a526f9308a3174849f261a6a1e749de4c5e241aca0be90af487d227b93171f0b1f825dc2c9a22209ce4c2eec2e8d29c98499893c46712159d0ab94bb26699208009b64c20043fba1e330f358356c2b7a3a210b118d3265ce21d789264c7f743c66) (ReplayFast.packedGroup 6 0x1f8b13fc82f2c3c56229506184d1f62f120acb0ae5830ac18360c3104c4855d43c520bf506484eef610021fdd0fc58356c130215bd0b7887bf4696139bd9f78855d41836161b04258792c4ff226bd85e58c902757b084b0f258356c16761fdb15ee4b2f6107a0933049182c8c19f128bd8fee82cec3e76084b0f2582f6c2eb628509d9ec3004107a093305b185d0464ea1fa10ed08248c3ef215b90552855cc3e16343d0aee498f63f12083d05b187d7419d2284d0adc8ee32687b169d0fa6490f615f208f905d085742607b083d04998244c1626172c9beec56f43f4617e29deecc36457bb17e319eec7f743c660a631f1a4b77619b215bc9aeec20f463ba09329ceec30e42ef929dd8b88830c263bb09130689830ca7dbb22dd0be74bb7610021fdd04ca8f3741abd2add9aae87aca65bb24410f5c48b76146a3cdd86b2829546eba0c750f458586c40a22d5c906ec24cc13660b9d1d744dd76146a3d5c93aec7e2415522fcc95aec24cc6e5a2e111a8e4f5767cba257496aec95d46abb0ca30ff14957612660cfb1448859ec2fe637509f2ecdae418e92e5d8edd85fec4401265d8600820f42ef608fb05dd831ec3b760ae7064385ae43d720c59042c85df4147217409bcec21ec190e3b9d8b5c87ae4673b17d9157a48e767ce20b309ecec20041aca36b118d8829d414aa1e550466826043de21dad0f4482b143ea52a9d8b92831ba653b1e9504ca831d2793b39d105ed4b2763f123e1d06528cdd418f6087b19fa85dec3ef6289105dd87eec3bda17fb0b33830a410ba32709a8ecd7d4152a3c450f6385b442cf63fcc9f0ec7c9466ea0c7b043d8321c3dce0d171a0e8a2443bda23ec9a0ec34c42da22db89c0ec7e344af1281d8bc48c6c413121e890fd887d2415e235cd05bf855fc61b123ed860087e24107a09330bbd87dec17761fbb0bfd8341c3d0e0847069387c9c2cce0c290adc85bd43da21f5d057c87de475521ddd05218342c3f42085d0bbe85d043d220bd50fc985c342ffa08329ab6c2d9c5e023e2c9cb6c559c42da1fbb0bdd485b612ce156705dd87eec2ef61ffb1c3a4a9b62fba275505ee489b6114a08849e36c3004107a0b63048a8562c58021f171b9687eec3e320899053e8311c182e33e899d6c26d42ee923ad863d8321c63712dad8b8b82a5c1776097b0bbd82d9c140e3c809f56c24cc3cca0d0b0585823e417ba3da1042348ab6126608650b698fe32695b084b0f258356c3fb630ad8ff185f8c114626949796c27c41889372d8b8b8225c152e0bbb063d825ec2ef6087b05038e1d24a5b08010bc487f8410221d789096c7c1c63713e2d85b38239c1776167b0bfd833ec70e9322d85b385f72445b16a51b264f0b610960b3b1a16c298c3d65242d847d8cdd42b220b309816c347415e5202d862c85df27f9b0cfb06984bf363d5233b5059849f3618021eb90b5c87f04660123cd8bc4878cc104a0bf89ae6c5e241aca1fa91a384a7362e4a1f99108648736531a1f7b186887eec3b3a1591187a4ab36100217890f98822c415112ccd8fd5834e2699b0d650f7287c24140928cd85ee85f742eba3f249fa6c20042f121f31065882812769b08010fee87a0c3b0a15bd06ad82d6c10960a4b061582eac13b217210f444b9363b8209889b26c2e743fe5264d8f8387ce2749b093304a38a22417760a6514ec4b1362f12092b05758c1543e91284d849985b1c112e3f8d90fa82a525f1b157304b282a524f1b17251ec64ee3615f21f7905218358a471b0beb060a4f6363f123b510614859947ca227d494c6cda341801318d8f19879ac167637b49746cafd41079368d869882cc42da231889546c7e24107a09330b9287e64421a16650f3282194185217fb04038281c17760c7b04bd87c1c128e1e470f7382a5c7a6217f90ab985df414a608849086c20f4152a2889066385b1c17760c7b0b2382b9c190e1f391e9887ae417b2177d0bfc87ff411093ff584258572c106137f5841e8321c3dce2d4895fac7e6447a933f58600834c45daa2df58b6885d026beb16650f6882a546baa0d3098fac292c145521f58552855ca7deb1725177ac7e6410f136f585ed87f8a4deb08971c148f78255eb08590ba04cbd63f121dbb043d82eec18f60cc71ef08a3d63b520a94987ac581c175120f58fc4824cc3b5216a515b48577276eb0c7b04034add610b21f3899bac7e2411f6080719d44b5d63cca35758b9282a524aeb1e33051a831d41836161b04258792c16761fdb0f598298c2fc53275860087e843b4216f8963ac792c11e61deb060a4e1d618021f89069882cc42da21ed115144ded63d6627b586b28598c69412bb58ec882cc2676b0cfb1ca485f727b6b172505a74b6d62ae61e9d0aee496d63c6616b3059b87e3c4992087f0fed88ad43c9608e106aa8cad62c361574915ac200417b61fdb061d8212c3c96174b0fc5824ac2c361fcb141a4dcd616761f3b04258792c1836164b121a4f4d619420830969ac2f6c3fb6084b0f2587e2c2c362434909ac2e643c093e358f598de044d293635851c884a24c6b17d90b5c4e8d62fb21740951ac356c11b6084b0ba58306c169624359f9088412706b1fd90bbe4a0d613023f211de4825d4154208309beac5bd43e1927d585ee82a5419ce097b04e348f567a621eb91cea821e26bab1ec70b3d833ea73ab17fd0bbe4a7564a220d3898eac20f416ea1783067a4bb562d220b309b6ac761c4dab1fbb04434eb563f121dbb043d82eec18f6177b040382cc413220c28946ac20042dc237a4906ac77e42f093f558400859843ec2098093aac91047f513b55933c8260256ab08010ae582f2c10961e4b0fc587eac764939558fee8cd141a7237b90bf1824e413fa0a830ade4e956184e16270f1382eec18f6167b057385c5c3ece0b1711124c1561aca0cf10ad282e125f2b164d0f2f4de5618021f89041e830a42ff6080705dd831ec15f60947043d85d042e320c9910ec8221410a61770934ac218c2b793a958fee8c054110627e4914ac20042f1232410f14826042de2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b2b8ad287e12665708011faa826042d320d389a95c564c45421ff29c95c76ec3cf60bbb04bd87c1c3c2e33ca9b15c55cc17260c849d15c300414f60a870ba0828e42d712c2b8fee832f42e7e25b50fbb4a0ae18f6302b864387b9c5b953fcb854a8bf2e198e16c713e5c2eec18f60ae71ee54cf2e2bce39ca91e5cd72c3c653dcb86438b72e1a2e39ca9ae5c592c66062c829ce5c20f448822713051985ae43c86177c9b65c564c2b8616329d65c219417dd2acb9fc187f8a65971fe304068efc42fb52ccb849982e745c2124cb8b6a85d0271970d650fff857e470ea17769fa5c31ec5e9708fb05c385b1c2c621fb905bc82a5246970bfd0f0282b6c1a960cea92a5c5e243c66324b0bf182f6c1096092b059d85aec3e923f8b0f594c92e68061e329125c2f0c43113c4b849987d9c112e2be10aee4e12e148e1f789425c24cc2d8e089717c64fe2e1aca17a51bc5c25741215278b85498c0b27717175d04b6858b42bb9238b8fcc85c9411092d8b8b8b8d62e1776212c92c5c5c9412dd398b8499826cc6171318b9ed082f72431717250fcc87c125d171e590ba04da2e488216b89345c24cc2d8e1f67044b82a54482215dc9645c5dec4cba248b85dd82b9c4881288b840085b842aea0bc1069c4bc2e3d860a329b85c20f43b761e7b05dd825ec3c2e15e71f594b42e111608dc9a85c96843d65250b8bf9821727217083d0edd879ec1776097b0f0b8579c704a0a329d05c2d344d012a0b84a68aed264170d1714d985b0c14652c0b9faa824e268170d650af8856945149280b8bc4835941a4a27010549856142b4a16050b3887d2267e71e5104c648fce100217890fff87cc411620cb10558835243dee158f05c78213c3c9e16010580859244c66170f0bf6827142f161fdd1d5985f8c17b61fdb04258792c15d6179b06ad858ac2b7a17031fd98d08c52e620730f474a5ce1aca3c730fc28ab342fee17e90ae9826dc5366327385a6889ce18f62a809e39c3594107a0ac50bfb8574c6f6528739fb085ae260e72e9306b2481ce2e6a1dac9fd9c594c107a37b38be1828cc3c2e0b1705dd859ec15ce0a870bbe8596465b939b39df082f725367083d0f738345c7d67177d051987ff4186526b385dd82b9a756721330ff18d2cc3fba26951581878ca69671fdd041e8328c111e1e4d0431856f41ab6084b0ecd8ab4c151e169d066a8e9547bc20cf518ea831ec2b862b489899c5fa43fa121338fee82f6c5c67084b06ad89a524c671fdd0bc58c94c2b7a0d5b05ad85d6c10960a4b0f25830ac3b360bdb0b7587e6c12761f3b0ff185f8c3b8a39d31a118884c136e3f531e694e74e3c661eed0ef687a3c151e2ad30f598302c2c1615ac9569c78cc3ee60b730fe64f34e55020c7b1c698e54c61a538d386b282b1441a530d38fc28834e76a617f69fa9c78cc1a9a088f13a9c298c5e853b53841e8321c3dce0d171389891042efa09d305194e54e3c661653060587acc3ea61f7305b98d58c3f9a20230efb4c94e2e061dc5175187f8c17b617db0fed8212c14961e4b0f65831ac3cd60aeb068d8226c2f361e5b0f1d82cec2b5608eb0b1d82aec2c56161b04318ea4a5d270a450bb2821124d270b530ed64ea4e107a34231109826dc6226088f057a8353446262a81063d8321c3dce0d170bbe89c4e107a32dd12208240c2c6523138fee87bb43d1e09350ed687a0c7d46098c9889ca84c3dda1ded0f4782a3c126a0a55063a4a84e71c616351a094884e1aca09e10bf48322268271e3311a4831d43b5a15e1052a87a3c151e31e30f5988f0c2fee33e38ae988f8e10a60c3312b082c5c3b8616590b3d8c18a63c70d650f1987ffc1a660d5d0b46827d477420d65156687b9415e60b991a668264a71c71fdd0f198594c2d061e8311a4831d413c20a5505478a68c3d6635631cb185fda6ac70d65056282e1272c70d650f428234c135a0c5d13d18ab343dca20630f898264c18663f4d058b8a5841532167b0ee18c18e150e1eb89031c2bcc13ea098d1461833424f470d65057285b14132608530579830cc123a0d171df08577253471e330505876347d47258106684ba8e3fba1e330b918c70c10c63d030bf182f6c10960aeb068d8226c2f3616db059d87acc101625c30f4787bb4478617f70ae98a48c2d060a0b14e1831d2724715f50b464a48e2c6a0c7504ba8315413c209b716118223c15ea0d4d14e48c52413192c239411877da68470d650bb282394559928238ac18920c40470b59054787e6410a61f39061982a1c2cf60b1691e1c3594158a1da504a987e124b8709350f29876b2538737210b464c70e3c660ca30fb982dcc10c63d030bf185f6c14961feb05cd87f3411aa1635063a4e30e50061df69461c35946ce22acd04728afc25e870ca30f594dd0e3e761eb293a1c20043fba3d03164185f8c2aea097505ed878d41096098106ad82d542b793e4384008ef24456a09c106184e90e3c660b730fb9828b244870bb7057b823dc551a17b69221c86445dc13843860f85dbc10ca17251a8e4fe0e600617e297c1c7e2c2c96084b0f2582f6c612a1fe291c1c7cec11b633dc96c1c2a943fe53583860d8586c7a06084b0f258356c16761fdb19ee4da0e77920c31194188c14192132838bc485ca43c520a2c9641c7e2c5e06164a9241c328c14aa0c751d018f40a410716350ade4fc0e16aa2fe89781c212c3c960bdb0f9d8c40a5607175b1981c792c3e76342c9e81c306c2c36084b0f2582cec3fb63103986c85f8a4207177305fe4f80e2f12162904484d80e2f12086906684e80e3fba1e33064187e8c18ea26b90f594d00e10c60a63145e87aca5007086514e64c00e3fba1575197c825d25ffb15bd0fd187aca4ffb08010bc4835943fba1e330bf482784737a22b50ff185f8c76fa347d042587e2c13d60d5b059d89fe41302084917be87bf47ae215bd04ba87e8c2c361eb30fd28b1d25efb080114988228469613b7d8fee885f42aea09750f7e8320c7ae23bbd1ab28212c2fd608d490bec306c2c361e1b04258792c1a96) (ReplayFast.packedGroup 6 0x8010fee8935c1a320b1916268212c17b60b930b19888b41a8634d78b918278a49af0d6519ab85f946362092b05958212c3c960bdb0bad8f9e42fc533578fee8815c6d620ae106b087e2c18960b4b14508212c1496174b067882f6c2d561ebb046d855a412163e7906288254c13c616311be4856f240af279704858ae5c42e216ba93cbc594c68d13b9784c882ea2572f08010bc48242c3d7609bb0add8292c3c96174b0625834ac3ad61eeb0f5587d2419e215690622822246a8e0ca10efc821c41301389797a5858c410b22df4904bc785c49162c16978bc321c538d371786008359415ae2a170afc85ebc14ee0ca504c88b22c5f96392b054a858c42ef216d10ba08216441c22f4a950bcf09c1a86392b15f38b05e1802083d0f0b82c5c1776167b057382a1c2d721eb913f3c5f643fb23a1a95f3c24cc2c660b930ab985c5c112e0bbb063d87c1c538d31e784168879e131231f505cd4bb9e19e21e889b73cbe5414ed26e7937a824ca75cf08050efc4ab9e1aca15f90ba78c6e4176e0ca504c88fd2c190d28e78fc482d8c100e0a47050b830a41ac61665047c4ad9e3b261e9d069648d9e3f1208070523830a42cca1ed1057c4a59e17760c7b0b3d87c1c3dce32dd12208a86a74cf178906b2824943e92095d1bc5833c4478e095310d34a19e3cf63e290bbe4819e107a0c870f73880b43e7127a78aee82d9c4f961f6699d3cb22c2d2216309ed3c2e4c2c652da794a385994509925a78f2382d1c2ff2088498d3c59ec150d21a784008359463620cf1060a855a43ea2098114238566410e20c05044482b84158208b505fe85a3411460af49b93cb22c2c612727849c8b774100209391fa48ae6a7a4f092b11638212c114636f49c93c24cc2ff60a0705dd825ec3c2e0a971135830ca744f17fb04038c89e17760c7b12e34f09e100217890fee826542b2a1e0f053185f8c17b6084b04958226c3e92095d0b464cf1e6a820c2891e3c7f741ab615bd04a98eaaa4b8f1f070f0b8a71e3dce39ca98e3c7f2c68ca174b0fd1830ec2fc526c784008b02c7eaa3d350eec48b1e3fba092b05958212c3c960bdb0bad8df72618f0933068382c1c17761fbb066382d9c3e2e0a9518c8857727a8f15d314d94b51e2fd208889aa3c35943b4a1f849ca3c2194128929478fc4824cc100e1f67044b830a4705215dc9d23c2eec3c2d2a4786b28f21c3df209f90bf287d942bca3f870efb4a11e3b560aeb04ec82e127f0f2acd06158212c3b560aeb174387e64430e17f7043282f64539a1f3916008d2243e0d21878fc28ed346ac52e878fee830f413b20b850bfb821942f1629cc9e43c20f44d762307160088fcc2e2e08970fbe82eec18f61f070f7385df47a621f990efb48c1e47e61fdd061e87df43c7227db155d89aec600e170f05a687934136e088f045187f8c3fb61e4b0b15835942fd22acd05628d7ea600f1fdd1bbd897ec3dfa16550ff18223c3fb60d4d0f25826dc2c5622129afdce30c2fed25fb931d82784136e0d4d04478228c3fc617db0fed8292c3c960b9b0b0d831d41aca0ac50bfb828d43d1e15d312b088f8c3e263ada9bbdc98ec13c209b706a68223c114616550ff182f6c2fb61fdb04258292c3c961dab057585b2c3e360b9b0b2d858ac2c3634231566831d4146a1e8f141587d9c112e3dbb0547820b43e2625610bfb8d58c3cf209d89eddc7b344b76091d1b5d496ee12661fff0aee82d742ae61d73064e8daee7c060a0c935dcc8ec1ac93abb8f7a87d325577282b040387d9c112e3f5b1ef082f74151e091d1b6d8223c114617550be68766c40720b9a959dc3004107a087b06438589c3dce177d18ea8270c11ea16b504a185d042c420ab8931dc35944476343b191dc2f9452b5223b86b2832243bca16889a1dc30ac2c561e2b04258792c1a960d5b0fed8786c559527db85c687e342e1e2ddb063d8f76e2c4e2a5a96edc201c3ece08971ef082f746db6088f05268e82c136d36db8fc48de6c12653adb841682a3a55b70c1b0aba4cb6e107a3c9b1a6d8f6ac19e934db86008c754793609d5047a8836e2d6a17409fadc7e24126608070fb38225c7bc20bdd0f4e8267477352d5b865a82ad42efa15d50ba04a56e1aca0815186c82cec42e22acc9b2dc2f743b3a2e889d2dc31ec54b71ee7068b8866a44b71f89049982b9c3dce0bbb063d82d9c100e08971ef082f746f371d9d0ace8ee6e57c20c2895cdc23641301339b8f1985acc166e1f8f12648fce46361399b8425830ac6337219913a24866e107a3c9b1905858cc11ea0cf50b218780c2ef9229b861582a2279373825041e4b26e10020961067082602713723cb06518be0a61370801046d88c942e96096106708dc927637083d04998274c2da63d1b8bbe8564c2ae5351b853f87db416fd391b86388260252370d650bf488ac43d113e1b8600820f4187208391d0dcba2c2ef92a1b841e829642cb2336a9e0dc24cc64ea1f790adc82ee4154a16310ab98ecf43e160bdc9bf5c5e2417b617db04258292c12560cab15d44b7ae3fc617e306518c92a73d720eb054a4a7ae4c7a15dc98f5c2ee4152921eb854a85c9410dd2eeb859085c84188926eb841e8321c3dce37f516d5880b279d7080116058fd5411b220649c75c30d43b5928eb8b6c8560a61d70ca30579483ae5a1609329fb5c59944c7a0a950aee8edae4a16093295b5cc92c2fc5336b9d1585df246d7083d0bfe8580c3d71356b8ac682634146a0d5c94b5c7f7410c61f631f35c89842b792e6b9f908eae26cd71f890499876a42d4a3ba90aee489ae172615729e35c7f7466562c0b1faa82b641a721e990ade481ae129a0b309fd5c90f418012fab8401858ca6f57170b0ab949eae17220ba89dd5caac418a608ac99d5c218c2c6a168c9ed5c7b542ef92dab8fec8da026b570cb50bbe496ae10021fdd0f19826542b2a0a1f0aef87f7c685a168c9d55c7f743c660aeb059d85aec188a1eb305418242a715717d504564a2ae7cca1fdc9855c5d2c114621449f95c5e241256179b0fa4859742f59)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98705238285c112e64810adc877dcc702430119a495202c7031e350b1a9d6046d627c8126c0cfc043f1575818bc49c60414521f491450824ac3caa084b156d5c60610021f89061487b442cca263d0b1885ba410a21f710fa08ca928d0308010fee952043c6a16353e40855d42caa1e5514c05f2063fba36b105da82d2c6156080caa40d3c0410016481860087e2464fe1e65054a8329418521ed1131e85ba42c6233a705dc89cc29e030975063a82b046d620d6106258a28414960a29064d88d9c2f46098ca180c5e241256089b0fa482634145217a311b35940678960c28a280c25d42aea0a35052a82efa92031fdd060d8286c10960a4b06ad87c6c7cd56e01840085e241aca1fff04408320417c217e10ff0830442e921f97052b87d5c2dae1637049b85cdc156e1e49116f857e43fca095705cb878644bfd700192208e0baa0031f890ec8824c43da216f50614832943b3a0ba90bee87c34161a1ea30f1687f524bff178b0ee28b22c6dfe33f5069887b4475a936ff860087e241266300905a68353417ae3c7f05b68e4ac744e2fcb1815831ec2e0e0987052385a9c3cce1f67050b8225c64fe09b30f3282a54194a0c290f68898f4789633a70b748edac2e821fa11e0d4c9fe3f122dbf04994f1fe3f120933199f8acfc2f460863175f828d4186e1eed1c958e89c60560c7b044b8765c637e2dbf8ab98a134154a16651ceb830a2637f0b5d0f3282b4c19152ebf8fee8cafc2b7a22610b2a89e92657f0d5b05ad8212c14960c1b0b8d8326c18ea0c0d0f4682954123a0c5d0feb877b44f4d2b3f907b8278a667f172304718228c1946263f0ef687bb43fae0c37052a828d4131a212f063a498fe3fba1e331815831ec112e099715ef856f416b6175b05258792c19361f3b0ac687acc18ba080b16d34af7e3c6609331f77858d411360c9b04258292c1836173b063a87acc14aa080b0feb855cc3b261e9d16c148b7e1aca1fdd1df78897c1516168b040a8c3641676173b0f9d8771410960a4b0f258572c2e360c9b04ad85d6c3fa20b971b2f835347dde0bd713f7856f26cbf1fff15378575c6ad6296b11cf4897e6b3e0b6d122f85fb42bad245f84e288a7c172e1ded0f7687f5c186e0a351e6e82f5c1a9a2d9f04ab48e7e12ae0bd716cfcb22c5769359f984f827144d3d399f857585bac10960a4b05ed82d6c2e762bdc934fc8a7c172e3c9f1c4f8f1b2453f3e1f13684f27e172e302b063d89a04713f356f1c7789bba613f15d70bc5877147c3e2b1f05cb8c02454dd2b1f989983592663f1e4b0fed8b7aa7a3f083d159d82f0c1a060cf49c8fc31ec6f2208c91ea789b9a7c3f15cb0fe58212c2e960d5b059d830ec57b9221f86518c71c3d652c1f8ae582f2c3f9637b904258792c2e960d5b0b0d830ec7f0527ef845189bba77df1ee90f0c82e5c3fa215cb0fe58212c2e960d5b059d830ec77b921ef84f887a227ddf30091777c218c2c6a098c9377c353460120bd71130859542e3632cb1a77c212c167630d89c77c228c12ae0bd706a6876441662177b067d82eec2cf6171704738b004529217dc9ab7c7f741a9a300905eb899bc19461fe305ed8b8cc41ed266f9925883dc56d52a6f8bf68c9be74aa3a5b15404f1be2b960bcb0fe58212c3c96174b06ad87eac1876395497d7c7f74475e1fe317f887f6c3bfa2f4891d7c7f743dfa09fd14ea855d24b5f1fdd10d78320c15062d1090d7c7f742fc63d030fed825d43c96098314684cabe2d2217409157cdb6c17b93caf84ba855d413121e890ee08a2be3d4209809857c5e241aca1fdd0f19856f43f460a83049c85eac3f56084b0f2582cec3bd61eb30be287f141829212f99a48226a7c5f080106ad8236c1096174b0bd58306c1696093904ba8a22c4c49242f9373830a2705f0a331fe7858ca605f0a331de7858ca7f9f083d049982b4c3da63d1a9de7c20f4126617930ec98f73e2efa0cd30ab94d73e2bba175d05ae830a42ae620f51f67c764c71a12ecf841e87b9c1a2e0a330b1987b4c688122cf8f788e46a799f09331ac7826cc4c9e234f0f328ff2c194a086e9fa7c5e247d4217e30fa482f6c11a2291099a7ca0ac4d01234f85a68f53e3f123a55152d831ec2d8e1d670fb38f78417ba1da905ae8e7aa4c9f2fcb1815831ec16f60987052387d9c112e304f050a8b32c4d15304f8fc4824cc152a0ca50ed4856e42bba1f0b1fd54ce3e2f6e2fcb0f328b63e194a0a949ac7c24cc7c1e348f0f3b8e4ac605620970be18ea3a6d1f3fab0652856e2751f0c7b0b198225c44d5228f97a182f8a791f167705a68257a691f0b4d17fb8e4ac142a302b063d823ec73ae086e9b87c7f743fb609bb05f18fe2c11461f030ade4b43e17761f070ae38309c3d721f75042c820d27c1f26e7063d8589c1a2e220f1cfb8a96c3ced220f8600820f4172a17950b3b8ffa412bd280f91eb8f9e2601f0b7915744803e7bee1ea517fbc24cc5f960a950b52855cc67ef171719138225a7bef22f7141589b9a6bef1f71111d497de474217dc9cfbc24cc5b5a157305ce85a942fba17670fdd87a5c6a562bd8997bc274c2e8922f785c68a3dc59ef1e1705dd876ec412d38f79f0d85ae251ef3a7712bb82e5a41ef1fdd05ed85f6c10960a4b044d8356c3e36098d0b1a8b5de2b7a08a31130495de1266392b178b831ec11f608970ab985a9473ae09569d3bcdc5c10021789049982d8c5f96392b178b831ec11f61fe7044b8265c528e1573062e82b742d4a0a951a958d2dc15021f310458832c4156216010580826dc1a9a0a63169b8a91c19da0a8f0ec9888b473ae0ba29a5bcfcdc616e08651ceb856ba616f08650fdb482de666e0d649f9bc35944bae1db705318b4dc7c6e33378bf28c6c47e7217e2969bc350c7cf20a3305ad8594c14961ebb04854f8de100217891deb8212c3f16092b055585aec6d621f490485833c42ca6156906198764c2aee0ced0fa88c91413013bd785ed8278c2e463db891ebc236c7a8a174b1aebc2d2c6d6125d785318c75a73af0c0104c88e25a63af) (ReplayFast.packedGroup 6 0xaf7063b82ddc2f2e167705db88d042ff60807050382eec18f6097b0f0b87b9c152e4e71060d8786c10960d4b0fc5824ac3c566c610f44826242aee5e718fd88c91448e14e718aba82954f32156718f2a856f4166a0980bd38c77b43dda0bbeb538c20041aca15f924b08fc84c8e2746130d8855d412ea1e55055082602c8e30d65040a8c364167608bb042585d2c2b960c1b0f95830c412ea171105888bd82ef6335832ab055ec6992246b0b3d8c29542ae947b18f19824cc2e460ca30f598202c509a2da70ab98285415ba1d930ff9536c62f1208a31740889842e520890bcd8c76ec3cf60bbb04bd8785c2bce6c60b0d8d32c47792092b05958212c3c960c1b05ed85d6c559546b1840085e241aca74b10f98826dc2bf25cb118e850ac63c2e15e73800572c61aca0be5114f532c6583e0830ba58d3cc42b6e09c505b1978c43dea1f4d055385a9c17760c7b057385c5c1a2e6c613d9853cc61aca15f939488d60cd3227e90bd98c55dc14aa4331063a828d460561eed0ebb50cc61aca1e33060d8286c2c36358304258292c3c961fe5059d9bd843e361fdb04518ba0413c60d1d1a16578c61002178906b29774418361e1b1ac18212c1a9615f90bf2857943f16092b044d8796c3c5617b71b58826243d121db133e8878d413020bb1192287d242aee65c1067887e642e4a08530eb987edc749a1684b3e8c20042f121e330fff87a34131a160b0b3487d241aba0bb113bc577461aca7cd10af282f94d3227e910400835946d620ac50aba825d468761fb70f1a828d413021d770ee0835543dda15d3111d855dc17b208650fb88214c3e8a0c331d2385d1af9a30d650fee9ea44c1a21fe5186c85cec3e760a4b0f258326c2eb62eef3e70856f2c1a30d6536f0857e42fca16e50bdb98e443f160c4b0b258252cb422084b05258792c1a96082b06158766c14b60bdb065d8326c3e76159b0fc4878ccbf2247413428831d4146a1d77066687bb460560c7b0f0387d9c112e09972228855dcb8a2082d11218224c11920a2919c78803c3d655c518ed88890c2e4a29cd1665991462f220ba8a228c7e241266169d1ae75a14612aa0bb50abb87a342d3a1ded062e89e9abf2317890fee878cc2aea098904aa82d543dfa15fd04f18298c3d66227119f858e46100236b12670855d412ea6f611eb88212c13020c2b17265e646d8c21576acc8c34ac3e916991ae7096842932331bf1a855c6461002157504ba827045fd17e9184008fc842aea0975160f878d42fa209c104c05ea461aca09770afc9b784e5230d650f458205461b223cb059d8fc847fe94c9186b287f743ba20d4d238882f943fca30d9059d85cec3e76084b05258792c18360c9b0bad8bbbc2b7a295b3e7051c46fbc208010bc49b8442e621f310458832c415621601058083124111e5e1104259bd842caa7111050d8292c2d960890b888c31d4146a1e8f04e287bb4548d5e11856582242dc236a1137b08212c18365a112ef08dac4aac15a11b27087f72d42308010bc4878ccbbc208a30b2a93f8418360a1b0b0d8212c14961e4b059d85b2c3e360cdb0fed85fd413c617290531822443d661ec1108153f86100217892ab0831d411821e3504c087e2c10960acb0b8d822442e5217f4bef0d0384bbc30c8f3a705b7862f121fdd0f199f384dec2084b0615857ac2fd60bdb0ff185f8c10c60a630ade85d6c11b61e4b0ba582cac3e760b4b18d887acc6d6209890f44823cc6b9a23b10fa45f38699c25ce191e587c8c5f054ce19b589c382e9c30c6f2a70c7714c64164e1862582d2c1496174b064d8236caec170e18400855d47e060974a070c7714ccc2173123b05bd863fba089b06ad95d865dde15bcb3b0cbebca2c1476186b297e842fca15e53ad052d863fba1f8b062582d2c10960a4b0ba585c6c193608db2e305558610021fdd0aba825d42caa1e5526d0525865f060ca33f30545863fba25af1f17856f2fcc31e330b258a2ac59061e4b0fd18dd0accc31e3931d087f745bd60bdb0bed8212c1496089b06ad87c6cb8c32eef16bb5b1863bda244118175d1863fba1e33060d8586c7a06084b0f258356c16761fdb0ff18228c19462ffcafd0c7f745bd67ea105ed87f6c10961e4b044d8356c2c362eef0aba859542b7963a186b287be42fca1f650af29e8829b431e3529905d686fd4267213e508306c2c36084b0f25997043fb60ca324808218c13c57ea18fee8dac43f160c4b05a58212c1496174b060d8326c11b66fc10b2a82ed42b7a086304c65f2861002178933908306c14361e1b04258292c1a961f8b04958226c3e361e2b0fa48262417620d2904c0830343c6a08e304c659c8610021fdd0aba825d42caa1e551eb894c862c6a2980b190dc704591647410f68859942c625921063d8321c3dce7921a8a096b02b243170704c38291c2d8e0a17044b99204152a1dbb0f3d85ee41776097b0f838579c65b97a218bc490b042c9217a92c109c704c4430a6f0ef687e24744e302b0614831ec3ece1fe7044b8265caf815821852a9bf0418360a1b04258292ccb821f1b068e87fd2df83157523e0936046d6157c18ef68e4acd78147c18aba831d42c6a7c80b5e0c2d8c133a15dd062e8ea642cde20f513458825c3b26352b2ae0c2e8c445965c18f198226c16761eb304ae8298c2b1971c18fc48b22c8e820c290652826442c6216d12d60831ec170e16c7180782a52b5830c01043d8321c3dce1741042c8cb72858370410ef687bb41002178923208b22c8e8248c10458832c416023f86a460c7e24fc8236b10570835843f1628a10425828a41836171b36a0830a28e83083d0bfd8201c17760c7b0f8387b9c488232dd0b5c8316470696d41860087b442cca163119d39850418f6087b064387b9c2e8251419220898d2c28316c718f591a02fc83178922808306c1096092b0fa4828a4551946418bc4877dc14de166f052a828d418ea0c1b050d8786c10960a4b06a587e2c12561f1b0f158dac43e921ff5069482622e083392b1d138bf2c60560c7b0ebd823ec2e0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2339356cc7d3c13e21e89183998b6669a20c2aa16cc5fec100e0a0705dd831ec12f61e170f7382a5cd8c178d98f19855d45fe20c1b1e818328c785960d9841e87e647a621eb90f9c85df417b21ffd12d359d663c324358a3acc28bc2ea633e30bc287d3a96b30c01041e951a4aed21740a1acd77a4169d7d5993a98f40abab31e330fff9b86413fe1dff069b82e3c2f1e0b2f04cf8567c13be1f7f353885ddcc0b208a30b2a855d41836161b04258792c16761fdb186c8278c12de5b190ee28298c3d661d73049997c642ae6098b0f3285c9416c62b5d054a85d343d8e167b0f53581663f125b993dcc8771418321fe9061495e662ff6080714b38301af7331dc529cc56e661aca168b0f4587f94aa3153998fee878cc3ffe5561060d8586c10961e4b0fc58356c2db60b3b0fed825bc2b7a08630b1a85c0c13c60ca30f598202c1002093305b18b22cbe3215730ec59426413021f413a4c85f642da220670698831ec2d4e174cba4cc300416c65ac10ba0831ec2d4e284d0ba68599475a950998fff82484ba3267192d6057c6616c617171b9682eec154e174cb38cc2fbc18f60865142656c663f121f15258cc30643fd24741061458c6678e20bdaa18cc2f3449a20a1aae8cc254c51d56d198fee858d4793a2deaaa8cc20043fba1e330f599258416761f3b04258792c1836175b0aba959c412e96e1986b2878e49bd20bc5046b8203c141e16cf0b0f87a7c173e0c5f23f4857e498317c198618820c416223304a60cc359413c217e93c0c82f94b7d178198400955841836161b0f0d8212c3c960d4b0fc582f2c3c5626d1061887a2416222488a3f4c21dc3c327de8adf4c7f74aac20c1b1a568586aa7d326d506a358fa62bea1de2a1f4d8c843b5d7de98ed7977a6138a6de98bc598c829bd308010bc483594a1d217310f98822c419620ab1042b87bdc181e090f0ac78213c3c9e16010580831244d7668e904db87864b9d21ef90bf287d942bca1df704e28fe1ab9d3746111f98595418ea178b0ee288c1c3dda0a350f475a3a61aca15f904f0898eaa1d36a713fb4916a281d3218b05fb5fda61aca6b690ff293da692c236b0bbb4c760c2d7157698bec85b4440ce16b90ec185be2d6d30d650fee878cc6d620d61057087e2c1896164b05a59258410960a4b0f2585d2c3df20acb060d85c6c17b609cb064d87cec11b644690b2a82ed42b7a086304f18328c17ea15f50f5992d842d1a095d0668509a617761e170619571a612560b3b0b5d90a22e8d317251746551a610b216910b3c511a618ea1fdd0b1a856f411464db106468278ac0d31eed0f3f947c2ff530c0113f3820f2df532a1b196e53ea618f60b870ff382ebc107a0b630fcc821e42b4643a906019f0a4110d43a985b188dac2b455da985b187de415f21fd906b1556a610b216910fdc516a61aca77b10bf287f943eca15e5307885e2c138a64a8bf54c89cc1a2d5ea9852a855d418361e1b04258352c3f16092b0f1591e22d5531f89049983094144a0a94b154c7e2412660c1d050e824bc2dbe0cff0b7f89e9ac9531f890499955841836161b0f0d8212c3c960d4b0fc5824ac11361e5b059d87f6c3c567d29060e82874125e16df067f85bfc4f4e1ded23c485efafa53083d0499918a4c8521e230591875bcc2524789063f564a65bea1630b494c2e1c46ce0ca504c8829e2c25309890ed887e642e4a08530b42821e4168e6629863d82e1a8c53083d04998244c1a2617130bb79d0a4186609173e14c7eec1a8e238ab614c7a24cb920988ba14c77b48f12167eb214c7e24126647c906128289419ae160f0f678247c175e0a95066385b1c17760c7b05738321cf24147c9860087e24eb9216410f20828442c22179736e49f7262c623e1118155b7263bda4789041b5d726d39276f0aae4c2f64728d65c9840085e242f62087112385a72618021f89041e97924168217190f8c82264193215f705c0821042f7a0a7d0ba79052486921e8904c487dc43b627ef10b179b12418f60b4705e38209c2f4e0c670bea87ad4b69247492064830a4194a1f04a064c24cc3ff60a070fdd825ec2b2e0a973fc4855ca8e931e9d0ec9822b2b69316650f6885d742dd21d6d05698c31a86931f8918dc8ab9c3e0e0887064382eec3f760c7b0bfd8599c2d8e1f671473830a43eba5e88a0a4c77b48f120c2eaf24c3004cf120d4105fb9e9243bda47890b475e9263d12098923c49fbc42d1e098f36249092618f67c498f73891045d9d6c498f19824cc112e09970ecb9fe242ae61d73055287a743b261eb30ff98298c69ad7f898f198202c637e1eb30bd18328c13c56789a04491e2691e21e88bdc4c31ec190e1ff90fcc8cd643bf21f39057782d6417095d898fc48201c130e0a470b638799c3ace1f67050b97a24c31271898614946262cca263cb0c4c7e2411920ca51cf557a2612662da70aee826cc3cca2d8f042e51a26126622ad0ee98799416160a950aee8329476d542898bc487e243c6609330f36855b42eba0b5d0b29830a42ae60a290eb987d243d660a631bc55022618021f89041e90824172a1795042a87ebc3ebe1ded0f44826243ee21db13f788337cc2123f5b063d85e9c18ce0d170f9682cb43cda156d05e9826742eba3fa91e44830a2c2136609063d85e9c18ce6e09859682b743cd97609856982d742cd966098f19824cc112e09970ecb91ec413c617a305319264284131e8904c4876c4fde27a71320498c8414dd6409840085e243f1209330fff8e89c60560c7b0f0387d9c112e1d9728f8957c43e920a2905d8830a41302175d0f1a822842bba1e9d0ab98202c12ca0ad306ae8322c2f461d8caaf8c5e243f1217a90634830a4c4420ca504ce8ee5aa3e363210b37587c610f63bd93cd85fbc6100217890f788c1c29de33fb104c05dbc616c615b70b3b82edc3d1248f10abb877b4f9e252f1863d98bc62d4e1f4d1fad5f3c63dce0d171220828cc2c662ecf0bc98764c3aee233904f887eda91e308010bc4979c4131160f1840085e243c320c950f8a856dc11ee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ce58bc685afa99cb15b90fbc5d39675ce1f84aa72cc6c4633564e58fc4824cc100e1f6711a083074143a1edca872d9d947c5a298d3cb289572becb372d16005bd961802083d067a8b56c11e9676594c6887344eba30d0adb2c31ec2f864b658600821ec190e16270b5c823d419ea0c6112655359610961f8b115855596192a1f15333287b72f2cb1d9d0bee5659612560b2b0f958212c3c96174b05ed85d6c11762bdcb732c356c167633dcbb32c31ec94c956658f2691992cccb63050fb3519968f8a4a65063d9a9962c4e6da4a532c225ca0c97265943385d02a4cb3e290f3d58996d44a47c5160085c5c112e0bbb063d8309c3dce45c4a232c2dd4184e162705dd831ec2e2e5065960098112c0cb0c610b5c5019667ba2c82bfd2c35443ca228a0b7d2c20f47f521e1705dd85f1c15ce09b50bbe82b543ae94ba5841e87b9c1a2e320b1e4d8274c604a1632b6d2c7b9cab894da5863d9d6962c4e55a58be1875d2cb4b08010fee94294814a0c310418972941aa21e513d928cd14d54a086319ee856f46dca1fdb04c08792c3f563f48b552c20042fc62c830fed826043c961ec11666572961676173b0f9d8212c14961e4b04d585eac1756164b0bad8cd14eb7150a58ae58d3bc78dd40a5841885e244c8216513d928cd146b8a2109192087d22f64b08010bc485d6c11b61e4b0ba582cac16961f49192082602da4b08952692cb0042e2e089705dd831ec184e6d04ac92c20f4126617930ec9894e2a24b1f89040387d9c6cb617dcaf12c7e2474aa2a5b063d8201c3ece0bdd05ae85d74485d6a258f268896cc08a47c5063d8589c8b897c25853882222b84b09330b19828cc3b263ba8aa12c7e2412660b5d0bae855cc18521d9311165c0962d3a25f736305809612661d8b04c5855cabf8b0ced0fb6824fa9f8b41d91767823b4145d67c59244822228f8b087b1304831ec100e08971b6d8f782a78b1e330f5982cec109615cb05ed830c458c21fe2aae2c20f4449645c58600820f419ea08f5056a85b54a38b20db0bbe5871619ea08f50f6a8d6aabd8b7c8506af5bb163cbe1675060d8286c2c363d0304258292c3c96092b059d82e6c17961fdb186c830c410621fe30bc4878cc14c60d510f5987d243ae61f7305b9828a43c524b450616891042ebe1ee70b4e831ecb68967458bc485ca43c5217ccada2c7e24100e6500a5a2c5e241aca17e920a2829d41836161b0f0d8212c3c960d4b049582f2c3c560c310418835443e921e2922bc82622828b17890fc4824cc19da08ed0baf8237c2d3a42d91767831ec3ece08970aee831742eba0b5d0614855cc14521d7328bc87d241a561f2b052585d2c193608bb12d55c11613a63024a822c7b4c60496045840387d9c112e22af1ef05be163f262338a7c2c77448d0a0d4306b28c6c43bd2092b069585cac3e56084b05258352c2e960acb0b8d8272c12d60c9b0b35822ec13720891040687fd419461763048e896ac131a0c5d1b018577457e21f6705ac8a1ca8d0b0d6518d8877a412561f2b042585d2c17b608bb3b3c5f2169a0a5c85b982829dad90b1e33044d8326c10960a4b05ed85cecc8095885848e85772d10b1f890fff831741aba15dd0bd48ed22fe0b1e6904c657c163e920af10b2e826b2ee0b1e33044d82cec3d660a5d12d556c1612661f67044b8b6d2e60b63210bd754c164d026305863d90c162c4e6d04be82c262476b21e88b682cf47c6fe94d05b8fc9a7e493f215b50bd792814920a7105186c52416dc0a71058b9d822ec1496174b064d87cac80096e05b5028226c10961edb05ed87b84158678053b3c5a81650567af8a502c78cc2e361f1b04258292c167609db0bed8c3643dc20ac33202c5f8c4ea61fe2bc02c9bac18f6080704c38291c3ece0a1726fc500162f121f891375831ec100e0987052385b1c3ece0a1726fc87d242f520d51061487a34194a0c5d054a879945b4d4df98fc4828a42e220c290ffa85994123a29eab4fcc5fb493f309e10f2f5c7e62f5e70f905b685fb43cbe0a750b0d8792c3dda0bcb14ee8de128df30c7b13755ebe63f121e3304998201c2d8e0897227c87acc3ae60ca30ab985fd43cca091d2f3c82a5289f31e330405834cc5b4e48f9862e896aae1f37e79186c878cccaf27a790495834ac10960a4b0af585c6c1936637912d587acc18ba080b14158b69ac6f30d650f198328c2fea0cf3060a9d5e63d4a29ccaabcc212c3db5657986b2915e6158a69790677565e618f62eceb4bcc5ebc92f31f990b92900e2a2f30d5104188bce4cb817e79b9ec85e22bcf33c4b373cc329418514e798569855caecf31e330ff18f09c5e85467993738de42f4f3178936ec85e241aca1e330ae58772c2f96084b05258352c11360b3b0f8d82fac61b25fb90fa485c443fea1f290f8e830543d661e0b12d557ee62f120d650f1983544cb821e8d0651825a42fea0cf3060a52ee6100217890418830c4162217111daa576e62f12264113d0830c2eb7356b9069c556e659360939365c834e2f37335dd057b8c9cc1a2d49b985a68c9bae3731dbb043d879ec17760c7b04bd8785c112e15e7295c55ae610021fdd06188f3ac78d626c70f60830f42f3152b99e4d8e42c2c663bcf1fe797622d97308010f44826242d4215c104c0512e63ffe0ccf050f9b864133d48b98400835943fba1fff3c9c85a543d2a09950f6b8343c2b9e0a1f0f0f82b7c3dbe1ddf041f855d41836084b059d8c364ca7215f90bd7829dc3c325de8b29cc78ccfab22348bc9cc20043fba1fff2eac824641a320b190b2b85bdc13ee0ccf05678273c3c5e0d2f0f9785abc1aca67590edb857e43b8a178b3dec95764169e0ac50fa787e642e4a0bd9201c88d042ff6080705dd831ec3e0e1ee719a0500e617b20865054a8331c2d8e0bbb063d82b9c190e3340bdecc5e241aca0815186c9cf66167608bb042585d2c2b961f2b36ecc30c410621711121c557661aca17e905b19e36414aa082f0ef690b64468252f120ecc7b9c1a2e24410b198bb3c146617930ec9828bc2ca6) (ReplayFast.packedGroup 6 0x84b052585d2c185616ab064d87e6c12761f2b36a68ee94d59b08c1066082a2415e21f49058e8b7a2f99b08010bc483594836a6c8505ed85f6c3fb6084b05258792c12560aab0bcd878ec3e360b9b0b1d858acda9a3ba504608330415820a89057887d24163a37eb0506828b4164a0925045187a4ada9b08010bc48359416420d210f9082a243f621f490b2e855a4175a1d8d0bd28218c3ea55e4d84f899932dc9b0d65040a8c6c47e7241b4b326c20042f12784d186c906d417b61fdb04258792c1256162b0544831c43f620a711dd287d242e42340abc26c20042f120b3b0b9d87cec1176084b05258792c2e960c2b0b7582dac3e560a89063887ec414e23ba50fa4877e42e423054b1c6c3134dc31438db94687cfc197e0bcf26c6c7714eb1b7a8d2cba8300417420ad12cc6c7e24bd1a0bbb0bfd82b9c1852488d0ac888e72bd1b177b0f8382cc43e7216b90ac887b0c46017a8d86008b67c92aa5b750ba05ca366d621f8b0b2582d2c10961e4b0ba582f6c3e7608db2c46592363b620a5905425e23617b2688cac46c7e3480c9688d843283512911b1dc51b455c23618021f89049983074143a092f067f85bfc1a7e1ddd05b387d9c11ce0bbb063d859ec85ca1dc50edd82b9c190e0cfb055f8da2cea1b0d31059882e846311450d860087e241266680d31fa83074143a1e1d0ec7824bc2dbe0d3f0bdf879fc3bba4e15268a9b3d4e5ea0b670bb3895e417761fbb0626876ec3e4e0abf3afa824841a6a17410f3a87a4418aa0b0cb406c30042c1e1ecf048f82c7c2d3e0c9f37ca934549c2a75f5049087714d5520cc70f6382eec2cf61dbb067d8a622c7eb65f50f9f875fc18fe6cf526fadcbd4703975f5840093154130165f5b3da9bbd4fdea51f504c785dfc19be6f74a8fadabd4100161f58ab982e4c10657ef5865f8257cade96ef58faf85a3c2cfe6f74ab7ac2004deea1f0f0b478263cd5eb4d152c7a82602e5eb0c1b0f0d8212c1a96092b0f1595392d9eb0d65199288f5ae9eb177d061c8cbdac9eb16590fc982a12f1eb1fbb048b563d63f1a35833e8a523d6107a1e430582820cac1eb084b0525830ac1a5654e4b7bad5dd49c2a79750f1f55dd688ea79752c8a87bd4a7295b758f4882cc42ef61f7b047d82eec3f760c7b069382b9c3e4e17e7064385bd484ea32dcbcbad6b94177d59758600820f41a622d9f0bbd87dec11f60bbb0fdd831ec3b760d27057387c9c2fce0c870b7a8910465ba16b9213a8d8d42e814275860082d8c3d2228310b1082c342e1a159d0ed1511d610021e3f049f9fad49a2a1dc504c082484836a163f1216831ec10f60c870f738b6e2cf6b5155335a878fc127e163f270a9fad4836953b58ee28cd3ac76b0815186c82cec3e76084b0f25830ac2f56164b2adc516d62f861dc50519566d612660a733cdc526d61256162b0fd58c6c4ab7141b58bc68b7aafd6b0bdb0fed8212c3c96092b0b1595392cd6b1f89049985e2ca16a0c1d050e878dc3b1e092f0b6f833fc2dfe0d3f0eee85fb416ce1f6705dd831ec3b760ae70b138f26c8b8950b5860087e24ea6a16410f20828442c221fc9045b87adc3bae09310bbd823ec19f60bbb063d859ec15ce1717068b8239c3b8a2224ba9ad78d43e7e0cbf05e787c3c12be1dc5289a524d63faa0a030f86544d65b3e086eb09ad299418f61dc51815578d6107a09330bf69af54a46a097d0f398293c3b8a17c315409c8d618f64b64a91ac30043f12703504a082f241a9e1dc50be18c0ac74aa0cf5063d823ec7bc2090d10355c0d63f1209333bea83094144a1ecf37eac597c9fab1dc51fe55df56cfaa1dc53cdc59f5644b65bd53deac771441295bd59e4d98992d7ab0c01041e82e542f2a0b0f048f85f7c147e4da525325375610a60d2cbaeac56446c2155d585dd859ec3b760cfb14c6567561802083d04999e354485a1573063d8567410f60c870f7385d04531a16d10bec85dec3ef60bbb0fdd87a1c108e0d270f93993542b721f790b0a85ae45b562548b26ac7644134637d4bc6ac79941802083d1216831ec10f61ee70ba08a6342da217d90bbd87dec17761fbb0f438211c3b0e1f790b7c856e412c626eb0ec885df41a2a1ea3062c859e2eaab15bd2aaac356c2eb6084b0f25830ac165621f0a4aac21ec18f6242ca8aac20041aca4c55040a8c3641676084b06158306c13121dc10fc6855d2b4ab4a5527ca9c95294ab1ef5392ac7e34f72a20b71ac1825d4b8ab0c8d05469b78298ab7b9518d8824ac16561f2b04258792c2e960bdb0bad822ecff296055868b9c09280ab1dc531545fe563f1a33dd105b5be563e3e4f958626922e2ef2b0d31059882b444f6147958ee290252f72b08010fc68d0ec6b062e4d0aba54e56b52a5e9520ca87ec4100217890fc68d0ec6b061e8904ba9f4542c6a28a104c089d0c18d20c8d34c85065613121f8d1a1d57a561aca09e90ef48c6c45142092b04258306cfa295a9586b2912543bd231b1049582cac10961e4b06158306c3b360a5b0b258266cf12944958fc68c912f12b1e330fff831c41aaa16891162833347e89409592169fc5618f65f15843d8321c3dce32dd12209fea42d714715841e824cc122617130bb7890b418f609c505a388e2afa2b1f8d0f1a825d2da2b1f8d04f1534563f16164b04258792c18560b2b2a72564561aca7e15062697aa4dc3208150bf28ce6afc2b1fcf0edf97d9498294e15840085e241aca0815186c82cec3e7608bb04258792c2e960c2b0b2587cac131246e50f445305618de2a9d04e287e64551a2e912c0acbd2cd02b0c7b06439c0563dce60d8a80ac7e2412661eed14665ff963f125ee5063d82f1c87ca177b0fbd82eec3f7608470ec387ee4142a0ca515f487de287cb1f89049887b4418520ca50fdc8561c3b0e17870fc382eec3f76167b04bd8349c2ece0907065394002bdcb1f89047d82e1c12621fb93372c7b44dcf146e586389eb963f622470ad72c7e34146a358304ba5cb96fde21e88a972d98a43f7162e58fc69b80285cb1ef506269b804dc31))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92306b282b144885560386b2820f4126660030abe875f418e61eb70bc582b1470854203840083004f00617410490820e41302174506388d7daf00708010fa09923413021ef1111d5400efd5235dcb001c5e2c3f12093325fe83074143a1e37049785b7c3bba0b672aea8239ad7fb2a1b0f5c52ff62c120d650562947f4cbfa4a65063d8321c9efa31b919a7557f62ba6788cb2fec30043f1216410f20828442c2245bd0498547f618021f893e7e859043c820a110b08878441262177b0fbd823ec17761fbb063d82b9c3b0e0c873a348355af9fb1ded27be953f42e9e1d913dde553f6b1fa2d9f2dba96074d6f958fda07e87e245b3e5b752c0e905f4185140fd8fc4823245b3e5b753bbe53df64db20aeebbbec7e24d6fa417d36be830a42ed25974b5bec3004142a7d7d1bca965d41742598cbebec7e2411d25974b6bec7e2482fa0c292cbe82eec198e717d054a565f61a0e17172e568eaa2e2fb177b0f838785cf4f9417d8bfd8201c17760c7b0f838331c3c2e1ee7293e82a52f4fb0c011228879ec12f615e7293ed7a3465ba2441247a88c02b8fb09332fde961f41a8a16d30ab98229451122024ac3ec24cc142a0a650632855cc14120b931f1c87beabf7b174504a285f4c3fa60a15045c94fa411097bbd85988f9c463716bbdb172830043f124abd309e825041a8217c905278353ccb7a1d9105fb596f6b55a5ebca2dec5dec11f60cfb05dd831ec2cf60ae70b8b8345c11ce2a6caf5ec2cc42ef61f7b047d82eec3f760c7b057387c9c190e6f3ca55ec30043f1216410f20828442c221e11048887f24105208b70f5b824c42ef61f7b05dd87eec108e0ae70b8b8761c3e4e4b3d06ab5bcf6107a24412446877143d721fd90bbe8340c46d6170ca59ec20f412664d3d0ab99c4f42efa1e650fec87de29a7b159d04d187c32aa7b083d389e85df43fb21f79067c85854eed1713d8f518316418f1613d860087e241aca083d36ce85f9499ba0b950fca8243c2c3e091f0b6f85f7c147e3f910fd782cc447d2177b0ece85a7417761f5f0bfd8341c2e2e0c291b6d8b0042f5216650f6885ba43ee247dd0570835846d6228a13b2e87e2a8fbb1dc534ee824c42ef61f7b067d82eec3f76167b0bfd85c5c3e4e08e70586940542d3a0cdf0faf88c949be969dd8fc487b443f1a56dd05dd85fec185275d50ef687bb4b9ba1f5eab6ec7e2412660cc70b9382c342b3a1d9d06148281c12f60a9716ba855cab9bb0cdf397a8841299bb44dd0f67824bcee3a242ca26ec20f412667a5d3eae8788c12460d230591879cc3b7a21910eb79a4a418f60bc7059887dec3f761d870f93831e43e1a170d042c85a743fa97d5db6ae91c548f296d5d860087e2412660c250512878943f660baf0ec882cc42ef61f7b05dd87eec3b760847040b8761cccb9765d842587ec44535665daed4956a45be97a5d860087e24107a0933060e828743c3a0973067f85bfc3cde1d91059885dec3ef608fb067d82eec3f760c7b0b3d876ec3d0e0847057387c9c190e08e70f86877743d460915044a85df47462265d1e9887f642e821d830edc85b4419f16d9daace85e2c8fda4054aaced4674178a16cf0b0f82e7c18be4d1d30ce8b002a33b178b334e586763f121717054b8ce241776097b0bbd8281cef29669d8fc4824cca63a47ed3e4e83094144a1ecf048f87e7cdfa97c9db24e85f7c147e75d518688fe441661649d8fee97c74109e1f8d344ecd60c6d627ce105a58b20c813b174b043188512be3b471d04d792994ee3b0c7b0643877146371471db98e9ec7655020c7b068b877146bb9731da3e294392a63b751d0f7b8303c121e084f0f27934768fda6134ba8ec7f74bc3a30d9059d87cec10961e4b060d8592c2eb61f8d208ec25d4e1c22082af0ec7e346b0609750b1a971544e85661d8400928743fb97a1d840087f74a2aa4a1d8fc68d60cb1ea7ce12990825d2f83b0b67047382eec2cf60cfb295655076dc020c4d05eb5107614ae4cad0fe7560762b220b310bbd87dec17761fbb06938771c3e4e16f5041e876742b224935197451fb62f121e33307682f143f8a08250bab8203c141e0ccf0b678287c2c3e1e9f0ecf82e7c10be0c5f068f877b43dda089f054f87e34146a7ced1b5887e2c2c9642e50ee28212c3c96171f060d82c6cb2ea0c75057a8314412aa5a10be76d32b412ea171f060d8212c15d61dc5387682d6417b21f6f04f882e12e1db59750f6896632c1db436d048c827dc159e09cf0f1785cbc3e5e0aaf0b578773c3f1a1ded0f76820bc145e4d8d1f6e50db63fba1e332736832f410460c23059b87e3c2e7e1ded0f76821fc2afe1f8d0ef182f6cfd6a084b0fc58dac2dcdb63190ef1539b68cda0cb73700999b63f1a15d6a336c7f743c6674ad0b5e8204c18260a130b098593c129e1eaf052f830fc15fe17ff045f877b43dda0a7f05bf926b41ac20ae11b5887e2c18961dc504258292c18361d9b0fcd87e34146a1dad063a87ab415e20909052a8317451421fcd0adf828a4123a2d9f2cba87774b6ea0b6705dd972b2935b0801268a9dab413021ef1069a876b42f3660f50fcd5dab618e20d5504168c79c53e21d9aad56c2cc42ef60bbb069385bd2a55b0d31059887a442b225cad86008b9743f114cad8f7a93e52e95b08010bc4877b43dda512d0b4085cc43e6208b1065882ac43dee0c0f04878563c109e1e4f0b0082c042c92170f054789aec3d1e1f8d051a8d60c18ea09551319574b618e221e72496534b610020c1b050d8212c14961f8b05cd82604925b0c7106aa85f32a25b7c2d0b4a8343c2b9e1e1f056f8777c107e522cab16c5e243cea0c1b0f0d8212c1a96092b0f159f412a45b1dc53982588b63f62171d0be65f0b68a1a0c013de68583c3d9e091f0fcf8597c163e42e50ee287c7cd5520cc70b6387b1c17760c7b0b3d876ec15ce0c87067d9d43491197bcda5e69cf34e51a095ea5e6dca343e1d73cdb84690e34e51a08010bc4835943c7e093f0b1f878e42f1a6e4d2f269f33413ca30d9059d85cec1176) (ReplayFast.packedGroup 6 0x3bc925dc5c8ce1aca7bd33019857e413c222b12c199e64c2c4e0c7b25329c34c92c20b5eac19ca0acd0674a6538699258480a6163eb019c59dcbfa540339b589014c3ced5fd3a0298c0ac3cee0c7b21729299412ed47d3af269f332f7a70c0106b29a34c2bf217e5290985edc2cee40530f3b932b412ee225b25328910418f609a706338345ce04a1577376987d042e8217d90fcc92a4adda708012569830ac3c56084b06a587e2c3c367d1504c052b4e13121e890fd887dc4634a27450fdb9878c3aed4cd3843287d14152a27e10ba35134e2f121f4904268c902d1a76b530b3b9434ae1a74a65141c5434eaea61577270a93d4c80a6661d0f3b53d4e80a65a550f3b55d4e7eb60853063d9ed4e3dce0d171f205ad4e1aca17e929a95cd4e11e60c14a9a9c3004107a5e5305ca85e54109a5f93042587e2c12560b3b186c9c14c16be4a65063d8589cab4a095f1b189c94abca75593202982134bf26084b0fc5824ac167630d938299894ce4a727fd1a1d91e22c4a7083d0b1f8896c94ca2441063d8345c146616330fc985df43c864a930fcc821bae0a71e3325dc8887c6f7140538fc48e47c86095f93840085e242b960c2b0618820c413121e890f1485b0411420c69145054e4e1856162b21c9c212c3c96092b05e592ee29b271f9305c98f73aab27084d05a88af44106179938600820f4172a179505ba8257aa32717c306138589c4a2a1e26af49c22bc3d5e0bb73349827844129669398dc88254190e15b53b329107295273d15045c5ca4e3ba254133a4982f3c74160c7b064382714637174938600820f491260b950bca9624e791e22e904af5224e138a6112b849c359419460d2513c55024e4e4e1fdcbf89c33d411ea57130b108340ca3895713860096c4c19720c610ba056c4e107a7d13067a823d4197215d52189c250c2ef97d139125820f2ba270bdd0f4e8ada29a2709f13c265d44e551a17250fcc82644b029791385ed87f6c10961e4b06ad87eac7d896113a4dc8bf2c6056392b1d139384e18f608fb0b838261c148e0a17044b9920410dd4a138fc48f33c18515213843d831ec8cf237910f328cbd2d82761891bc85304e169a5304ba09c2d942f0954138fff856d4f2c608130b5b8253c3d5e0a5f061f82bfc2ffe15ff0f0c9278adfc7080104ba8306c1436084b052587e2c2f360b9b0ed6834243de23b79041650f8e3b76087b0f3d82eec18f6097b0f0b8225c2bce24412cf1c58cc76360a32a4f1c5e2c8ec571e3862699ec2a3c776ad18d25878e107a15d31ea3830cc146617830ab68214c159966e3bf78826228dc71e89316c87e12b5c70c010fc4824cc509a22ad06529838c18521f0b04b187b446e1616310b7485a4417e21740ac71c78ac131168e38ef687bb416fe49ad053f5838e3f1208fb040385b1c46ce0c290f688599463d61630a3b1c7714b6c57b6386a6890b2b6c7632105b75ad8e10020c2b060d826242aea7d1519d85f58e5b4a1f850b50827629ac71717044b82eec18f61f07380a5e58e1aca1fdd0f1987ffced461fc304118308c2d660b370f9b87e3c189e08af0bcf82f7c11fe0bff0f7f8786480c617e50ff2857943f1a486304008278c17b61fdb04258792c3f16162b0b0d8f2ba90c736b10fc58212c17b66d14a031d5e8c6d621f8b042582f6c3f1a1de2abd1c3594a74608c5056285fbc2f16086514e6855baa74708010fc68778c17b61fdb04258792c3f16092b0b158586c63623caeacd1c2f6c3fb6084b0f2587e2c936961a386b285d943d8a0ac504bc8bb242bb176a38fff9990c13fe1dff049b834dc171e178f05978267c2b3e09df0fbf9a70c89456ca38fff8962a99470c01041e8596414b27264a251d948c3b8a1fff2b919070c2ff6080705dd831ec3e0e1ee73791ccb746d166d2304b755c8eba460d650fff97c5418f616c7044b890b4c04a77c3054a82b1475955d238fff9a48ada47083d2d60831641472177cb291c7ffc1a2a0b1528919a48e2d7e4f95062693da2a2474fc30fc49d88c3b220ca523a08afa46e4d7623af8a831ec100e0987052385b1c112e15b92ee15c88e3f120b63047d82c9c114e1fe70b1885bd43da20c290ed485a942d52088d0ed188dac3cb208871b048788280470c7b3fe1c21ec190e1ee720a153f0ee51a7a1cbbe1c7f74171a689d22e151f0e2e2e0a9705dd825ec198e0a0720e182a52c78763b506b250f0e3f1a358322215770e1aca1fff056282fbcc04a65c394149f60a8b870b8d1ac19f384888569c386b287ffc3fca096f04e29bb0a83871f89060c87fa418516ec38fc492c64f2861d9139618dc9c2da25ac1063d8225cc04972c3860087e24ee8650c32c6187b442da21741042c96b0418f60807373c8bd2ab1871631067d859ec3d8e3574a861c28543cca681538a15fd0e180216d10bbc8add42e8177438fc4824cc3b76087b05dd831ec2ef6158706638201c112e16310f68830a4194a0a950f3282de42ae609a3053c5e50e3ffe16bf27ca83134d6d17143847d8201c112e327ea0a1c5ae4ff521eb8af21c7e2410f63ad5063d8232466e966438f0c9810c171a0d4d37009b8648b060b5f0edf87f3c3e3e09bf055f85f5cd7057443a1d492d62a88747891f989f452888708010fee825d42aea661d0b1a87704eaa96043acc19160ca83a638d05af876fc3f9e1f1f04df82afc2fae09c52ec15ae0ebbd20c6ea5c1c21ec190e1ee71b458f86c65b97d83843288062bb070c6f3ac18aa74d0297583847d8cdd45d220b30a2c1c7e5cc71a0c8eacc1c30043f121ef535de823148a06094106a085ac43d6209b105e485f24149e0d4f06b285e2c158a1ff73681831ec2d8e08972b819920c3b861659327a9520ea7d21eb8b241c20f42efa0ae70b7382eec3f7609470fa39bc0c168a0a95045288ce2de070933050a829946c5557038499830e413a61ec30ba285d1c17761f070f0b822e410660b930582888a2da07083d05a38231c3dce64f53a7a5140e82060cd70f678247c2f166aa90663957543d8d4103841e824ccac06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e8922da858cc15a60cd304969b18415ce16e705dd87eec3e0e0c270fe385ae43eea17d904da5aa6e2f121f890fc58312c2c96084b05258792c18560cbb04e582c6c3e766b1b0ada90b941ac20977057a95ec419a217a9063482a2460563a270ed8831ec18521e070ece83294c8a16b1b8f19879dc3c9a26eb04bb831ec100e0987052385b1c3cce1f67050b8225c132e17c338dc9284c582e166528c4858cc509a15dd2f4487c4c1016091d23d88e2228c370d65277587be42bf217e50ff285b942bca087704db859dc176e0cf70fbb85edc97d61f8b0b2582d2c10961e4b0ba5820ac18560c1b052d82f6c19761f3b046d907ac3fba15b52656825d4bf222082a5f5c20042f1241eb0ada94a2c995a6b63042587b2c1a360af52358987ac3c360d4b0f1587a2411420c690668587ae823a1fdca0f5c7e248e824a1304648890a9dd708010bc49b3ac3e6208b105a487e3c2c9e26bb131d85c3c44761e4d0b158cc7c111d6ceb86b2878cc92d64c6b055987abc187e0cf70bf483594fed61f8b0425995acbf257f6b86b29d5ac117e1e4d0adf94e4cbc960b6f0ae58212c1256636b0562925e4103d636b8f44925e4103e2a8d0678828a45c81756b86b29372ccad70ac5040f925e416dd596b95d882d445661496b86b287f743c660823061185acc115e0bdf0fbb8778c2fd20bdb061d8212c2e961f8b049587f2c88964bb905f282b14cd563e4317f8531ae1aca7fab0b0f859dc2fd2706b05f29a1ae61b228712fc95c1aee5560b5f0f269e3cc12bd7fab86b2962ac3bca0be506b282b14d75616cf3dd5c7dbc92f21daeb5d5d7aac176e1fb71ac190f8cb35677b10f3b85f0c9b570865160b93f548b6a163304529be12b35709770f26879dc12ea163513a182a34191a5dd0af55de3cce55666ab3b55c2f3c3c9a1fceb355daaac3c9a1eef24bc831bad55716ef24bc821bae5571e3324b0912ac109615cb05ed92ee43fc61f2b1e938328c5f6144ab849582cece0a558ab86b2982ac2d9e0bb70bf49412ac1571fdd2fe5821dc94563583239582d2c59065ce1204e51caed4561e770f26825dcdc56084b049582cec61b22deb0fed820ec3c960d4b0b1582fac1312692b0b9285edad257178906b28e89c94264fd50bd487a9456121f48b715c2f6c836a4e150be1855dc8c5761f104298b05c2c656a2bb87090f0a94570d65040a8c6c4416e092b059587cac10961e4b0ba582f6c2eb608bb19ee5e0aeb2ca3bc8ac15c7e2c2c960b4b16418212c3c96174b05ed88e0abf9708010bc4835942fd276cb0f7a87934a0960a49068f9372c3f16084b05658572c18560c311578826229b97080124e582f2c3c96161b0aba9f4547de20980a4e5c20041862083138c8879443c36098106a585b04b1c576cba5659562c8b163ea115e88e684bb723dc8a565c5e243c66504b0fe28209412920cb30b8f879e492961f8b06258212c149615cb061582f6c175616eb064d8256c186208310f44879443b5e71b90fee87ffc3c7217c313758b05c18f62fcb22da8225c2ca622ad0fb7827c42f0a0d5d04ec8260c1506168d0efa8778a92975e4b05e58792c2c561daf38dc9b92abc977c1904005b92e10021e8904c485f0c4dd62c1717e5831ec8b6a1633044b88ab43ede09f10b7882a7c13020ad30f69831c4b24a089ea225c7f6c18761e4b0ba5858ac3f964d8aa825c5e24bf26084b049582cec61b25b8b061d8cc242e961f490fe58eae2b7176e650bf15ae2e2bd61deb05f58212c3c960d4b0fc5858ac2f964d8b8f449bc2c1311558b868f912e42e3d458bafc98212c3f16092b059d8c364e0a672530b1f5062e107a09331b3582c2c4d1608dd0ff987b4c3f5a160d0bbe834b415ce0bbb0ed354a2e1ab608db042585d2c16966b62b645c24cc2d3a1d931e25857744d165b450ab987c2c142a368eb845d7a4ce616161f0ecf8217cce160876b785c2004186208310b6089222ce17460b068f82784995a171f3f8a92992e61708010bc4835949c161f310458832c41562090f0fc78593c2c020b010624826dc4d7615f9370585c3c7bb62307063d9c34adc17164d34745382e1aca77b30af282f94b815460bb1829e82e2d8e1f671ef082f743f120933233c8de44111628f4ae05c35943fba1e33056291dcc87e61613061f8207caea60a7f2029822fcbfe60c7b0f739bbcabfe708070fb38225c7bc24a6505ee94054123a15bf062e82dfce3c60a551978934b287e70c01041e967cc172a179505ef859dcf1e6095f28c995692b3e770f320f99014caea6173f0b268b0aa83e778f3202993bcc2ddd6ef3868b9b1ca9de76af3122095dcc100e16c70eb387d9ce9e56af3857385b9c3dce0bbb0fdd831ec198e0b670ab38201ce9e7089705ee94054d826086ebc79c5934583e2a05192099872e1e71f770fdb9014c3cee42e504bb8896c94ca24412bb9c31ec1a2e4c72a3b9c2c24f2e61677067b87ddc80661f8b0b2582d2c10961e4b0ba582f6c3e7608db2029962343ced79739158827843f160c4b0b2582d2c10960a4b0f2585d2c17b61f9b0f9d8236c4992587325398257ca3267992a539caf74e1a60c7b223987b9c1a2e16ef3639c910498e71633051987e4c17262338a239cf76c18f66832ac39c7f743c660a130b09830fc117e17c31d2a9789411ea38eb05bf5dece1aca1fdd0f1990ccc14261613061f833dc2bf217e93f5988ac413c20c4b045f8292c3f363ddb0be18e954bc4a0c7b047a82dfc3ece0c350f568317417b97eb3bd599c34c149a164d063d856fc117e087b35325eacebf26084b0fc5824ac2f3658b3045f85f0c74aa4665047a978942b7e0c3505bf94e4ccdc61dacac59c2004ce6609813f99856fcbd525753053f5fcce44b64a65063d8345ce04a5443053f59cce2f123ef114988d2c42aea0c690b0d87d243c9626bca199c35943fba1e3339198208c18460bdf0fbb857e42fd26e3338999014c2e7d71338b268778c3fb622b50f258fbc465696e339158827843f16173f04259199417b61ebf05268778a9467) (ReplayFast.packedGroup 6 0x17fb0b8b87d9c185250150bee8267418fd7067a13485feaa0cf178b3d8e5819e2f1a3f4ea033c2dc4cf4d7fa7867a823d42d721eb90630858842e8167a784ce8c0f28f4f083d0edd879ec72160bbb04bd8309c2bce3c9b067a823d415aa16430bbe5d69e107a0b6320fd5969e8af649611f905e69e2c9622b0acd3c7f74836a0bdb0fed8212c3c961dab06ad87eac81260939069c9129c3bb215bd0f1a859542ce96aa7bc898aec2954f1f8904038261c148e16c70f3387d9c142e3f6b06145d29e1a9a3c6caa53c345c146564a78b789ddea894f08010fee82a0c13060ad916418f40c2cea0bc104c05fc9e3fba1e330ada9e91c18260a130b098784c1566164f0b1e82cf42f1643bb0adf85e34ec8e56c73713833dc169a7127063d8201c3ece08971fad940546a357127843d8589c3dce3c9b196d9bd946a356e278bc483594c38e17e30f3185fa43dc27c270fc58592c10961e4b0ae582cacdbb17c27840087ffcbc96539323dd8572c3b960bcb1605834e410960a4b0f25824ac3b5615ab05cd8316cbb8e0aed29e3826043bb20bc10ae082224185a0cf1058e8b902a78f0801050085a84f84a1798aee3c2004d38e1dd9050087cd42d421799044485ec47e5569c784008ad5413e215c104445871e17b60c3b042585d2c3f16092b0fe59afeaad8f1dc50be19f61c19ee080106b28c0ac72560c7b0bf48765c968e1f8b06258592c10960a4b0f258572c17b60bab0b7582cac2fc617a305b79a0ec582e081f0b199b91c16fe31bf142687a945b4a1f850b5097f6a968f080111589792c16de15cb0fe58212c2e961dab0575830ec2fc617a30f319a0ec582e081f0b199b91c16fe31bf142687a94fac56e4786568214c6a35764786b2857e416de5de9067b5e91e1aca1fdd0f199de1c10460c230b5987e3c2f1643bb0f5f85e3413c60bdb061d8212c2e961f8b049587f2cff0e15f90ab7977a43eed7f87bec387ddc77925edb2f255de1eab0e080f0bc590eec2e3e274939c39f61c840d738786b2857e43b5e5de9043b5f61e169a1dc529825b61e92c23f5522bd5d61e49224ba4aac3d001cacca59870bc69da1ab30f0d650ee29fa1c8c1649b90afc82e34b80d7e878ee285f0c93726a2504bb5da1e3dea70870ee287e242f86302b17e58e89c72562c17063d9284c2c66098705238799c3ece0a17046485994a3120a950aee8214c76d5708786b2857e492c2399f20da82f6c2fb6084b052582aecd80e08010bc483594126608b10658877142f86302b1c958b05cd0760c7b0b19916d42fee1f67044b87c4c2ca66dfb0fc2875cc19460b650ab982bcc16165884a703c225458023bd913755981e3c661eb3344285cec1496095aa503d59ec3c6572079f0f960ac45624cfaa103c21dcf80f73fb36035701e3d7e4806b603c35942fd222b12b7d5501e71ee1eb8b203c321c3dce37f53e898e3dad00f0c8723fd5201e12ee088f0b8f9801ea9b67cfaa003c225458021717044b93fee17760c7b0f83821ec8ff71ee732fd5efee7eaa4a32adfdcb51c1ac96bfb9faa8ef24bc9573fb8fc582d2c1096174b05ed8236cd3b56dfb857582cec6a8e2040aafdc5e2cfdf565fbbe899050a8bf70859062c8cdaab3f70c01041e82e542f2a16772a099624a83f71d8306b15fbeee5265bbaaf7dc8eb4f4156efbac158fc829df70b5f0f2691192adf772fb04258572c17b6083134ed879445ec972fb8fc58356cbc96280934ed5f3ee8ef63e1f3c15933ee10021fdd0418879441aa27b253bbd8212c17b617e319ee8218c117615bd0ba5973843e56657abbbdc20043f16092b32bd51dee10020d650f458205461b223cb059d822ec1096174b0ae587cac9af708310f2883544caf744d304c0515ee1aca4961373d8205461b20b3b045d8212c2e9615cb0f9592ee2dcf71e3339558ef24acf7092b0f958f49c1096174b05ed822ec55b9727b8ad5823ac4269627b8f31855e284f71fdd0f198208c18461f8f0fbb8778c17b61fdb061d88ad410961e4b0ba5823841256161b0fe58f90c2ae96fbb86b282c944a6177bb86b285e943cba1568a3ddc5eac87261faaadddc2714eb756bbb8f198a02c1aa61eb2a9ddc57ac9aca6b8aa1ddda8943c9a225b1e4d5b6ee456220b9186c5d6ee10021789384582e348c3666bb0f98822c419620ab105a487bdc121e1f8f0b278580416020c49152359aee2f120d650f19824ccbdb66d3b0fe2820942d9e161f042f821dc2bf222b104f087e2c18960b4b068f8212c1496174b0f2682f6c2dd608db0b8f9a76c17ca17c318158e4ac582e0c7b341d916d42c6608970fb78594c3f0a09f1054f974ee15a6226ab69dc35948a7615f90bf2833dcc9b5453b86b287f743c6649db05098784c3d5e0c3f059e833dc3dc222b104f0829843f160c4b0b25822fc10960a4b0f25879342b960bdb05d585bac165615bf3ded8339417ca17c32fed8207c87c6683b98158bf2c582e0c7b22da8261c112e515aafedcb6943f0a09d9067882d445c821711158f5ef6e1aca17e30f318276416de17c313759c6e45f960c7b160b8261c112e45b528ad8207c158a757916d25a76e615a1fdca4edd536cb5b6728d0f3b87934dc9a0976af6dc35943fba1e3304118308c3eee15f9373688ac2b5b70d65326d857e4a9b572db8bc4835943c660c150ad2876943e921eb30f8e8c3aaa9b7582b11585936e1002178906b2859dc176e765b067282f943fca30d931e19ca341676173b045d879dc10960a4b0ba585f0c185616eb0f958c0ac5f96392b063d8b05c130e089722da8594ca2b61fb738ad8ee941982639b05445c56e5dd60800a8adc2f6410ca22ad0b698274c2b722ff714735d96e1aca525b0af282b14e51a1fb70f3b85f0c87c64daaa92ddc16ce51a1e770f268c0ac744e2fcb063d8261c148e1e670fb38285c112e5d9b0bdb5c16e1aca1ef90b7285edcd53636b10f3b879344dd60c7b04038261c148e16c70f3387d9c142e08972ecd58e6e19e21f4905148890abb37392b250985f0c2cca5189160b8a1342bba))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7001057385b9c17761fbb0ae38769c3f8e0867294785a3c8dce568f2f47c28cc2c661ed3056996492ad1f0d430f619ca3c2b6e0d4d0bea87ad4dc11728fa24783592a51f0d6506769723c1a86748eae47c24cc14665d3b0b195d23e8b060d4d0adb9123e2bf26e66bc47d7c3c11b5588f8f738345ca11d488f8b58826c481d1508f841e9823e48820a332822858cabe1f174b1aeb955529e1f2ecf237385df43da643e6a387c33b49c2a6760ad87c33b410fd6b0f8ae992c3e10a60c32b987c23949f09530f841e87b4c2f06166cbe87c5c3c1a3e7cfab687c7e242e2e0a9705dd825ec16ce0a071f445643e2c9a6e66b487dd83c1aad490f85ec9f60c108e0c4705dd87eec3e0e16e73e8985ae2ec1f1f990b9294b946fe9460f8b2c8e7742d715a0f857387b9c2bce0bbb063d825ec2ef608070f3d8e1d2d81f2ce93f2b5303e10020d650bf48a46c459e0988bc07c35942bf217e926c55203e3c324c12b807cf76c18f664e4b007c8d04801f17fb04038281c17760c7b04bd8785c3dce0a971c175efde3f1209330be1877148e826417160b89bac468245b5063d92a9c15a6089704648a51c2ae6382f05368db2c5a1e0ae6a8fbc300415ce16e70f7382eec3f760c7b061382d9c3c2e0b070fe38225c8b6a16332e1293b9cb60a15dd04b28334c125a1f7504da821842f4216e8a27bc226c1936084b05258572c18965e4aa87bdfc9cabf560f7843d9901a81ef087b1dec97dde3b761e7b05dd825ec85615777840087f7413420ad90b3a877f42b794b778f1a879444da238090f4650ddef6ae1ded216c88d04d9d54d778fee878ccf86e08bd0fe1822bc2f3e0bdf047f828f41a7a08b30f5f878e42f161dc53dab821fc19da427b06a1909daf4ef0bdb061d8212c2e961f8b049587f2c444142778f3c9dadc9706156f063d8b82492f15477840083594bf2653bb3f5a93454109636450495855ac1136169b0f1d82cec13ca281d11e687d4c1456162b05258792c2d9615ab047582e6c2cb6163b05e5820c4186241b728db926dc6d063ef10eda8cfcc130149b78f4988324140951b7840087b04173141b7a4d68a2143d261fb119208d682ed6f0d650bf782b14bf26084b0fc5824ac3b56156b0575878ec88963645067282794a66e1df905389b0a463a20a2b0b15878ac14961e4b06a582f2c3c3667373b9b8311419e264a6bb9bc200419422a14b39bc5d4ce66e0aad053a827347de2727ab99bcb3dc926d533784009e4dc2ea654e504f8858ac6ac628470f2583284179626d0bc9bd1b8c2f0a16f1150a524de10020a7136148c7441456162b05258792c179642370f89858cc10661eed0b29855fc510a2f2d19208328460294237bb569c9eaf86f1fdd0f1998d5c18260a130b098784c3d5e0a5f061f82bfc2ffe1f330adf85e2c138a7b57053f833b4afae59d7040f55f5e10020d650fff82b14a3c65f9324d69dab4454a46e30425826042b4a0d1b044d8796c1aba69e70f28878d43d1959d7a8eb88d04100e71d7863d92e0aa3af1f8904999bd5c16fe49ad051a9bf8c1a8660d7063d8201c130e0a470b638225c10ca0bd924bc82a542b7208a50f929f60c11f215730614827442ed20d0b346bc258c3e8a4ca332ab85d1ac1af0c8705ec822e43f320b6eb7abc7bb4a24a15d3112d831ec488254a6bdabc77b485b27e5711a0831ec44b66054b1abdc95c61b21f3b0f2585d6c7cf27cfabaabc2004e2ae1788b2abc2eec3e0e08b8bcabd0b6446815957845c8fd84c9c949579cc087c1ae2af1f490648831a42d825bfabf2bd939494c95e57b44b8350c14661e17058b82eec2cf61dbb05439095ad4af461706b25295e48822c16b92bd885ce40d52578f9f87934137d4257860085ae43d722c1719ce875bae8af45fb041e5515e186208310b8882c44ff495857841e824cc12260d130b8992e5cd42e1dbf3e8b9265c2f1635dd0f0b82c5c1776167b0edd82a1ca22d4b97840083594d32e0ce504f282f9461b263e70f9d822ec3c96174b0b2587cac45624d7ab4cbd625c932f0b6d0bc585fb43bda1eed065f859fc2efe09e13c7995a5e1aca0d431f3c820cc1ab608db11928785c122e084b0ba582b1417761fbb061582d2c183e1dbb0ba38351c84055897ab8b9285ad12f496111589caaae12f0d5b0bad8236c10961e4b0ba58572c16560b4b388b55c5e1802178b061985f0c3c2e0b1705dd859ec3b760a870f139fe9afa2f0d6506728279417ca30d931f387cec11761e4b0ba58592c3e567117915892ee2a22f6a170edf85dbcac2e30d90f9d9f9e43c9679a6ab0bdf01c1a865a16a30bc7b843d8a65a4ad0bcee7418016a178f269285e197e7217b73382784c42f7ee71f3c5085e1802083d05ca85e542dbe17df3f335505e6f3a0c00b20bc76ec3cf60bbb04bd87c1c2bce7be6b80bd34948c1550179cf882f8ac02f16b90f5c8b6acbfcf17d926515bf9e14c60a5d04855df9e1776167b057382a1cd7f97be7841e8b6ac405a1eb8a5f3c7f7415fa0cfd0f0258f9e442a0d64a1f3c5e0c2ad97de7abb39b99abbcf1fff0f7f857fcc5cd75e786ad85d6c10961e4b0ae582caccecd69e78fee878cc14460af4a8f3c2d8c757561e7851a829d283cf178b27ea5fb9e1ab6175b24738236a9dcf1f89040387d9c8ccd66e785b198bc28dcf083d0bc98beac3e596ae78f4e82b7450960a150b7458b9ecb4e3e7906ad85d6c11b6084b0f2585d2c2b960b2b05a59a39ab1cf08530b195a39e7e424a32a473c212c3c96174b0ae582cac16966766afb3c30042c4217d4a7b3d990c11ed7767b321831daaecf6d671f3c59d9e77925166a3b3dc6242bb97b678f838321c150e0bbb063d859ec2e2e1f67058b970942bb96d6786ad85d6c11b6084b0f2585d2c2b960b2b05a58ef247e42516784189859e5cd61e513d925f99e9df6095eaf33d990c15ed6e67b77d9f3ea9ccf0b37065b9b802accf0af706a69419a8ccf3b490aee5e99e100e1f67044b9405294cf4267061985d7473660d16a133c7e2418661e17068b82eec18f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb063d876ec15ce0c872a03586fe2e4a3758a0dfcc09411097ebf841e8785c162e0bbb0b3d82b9c150e460f0f5c5eafe3c2e0b1705dd859ec15ce50eea95fc20f412661e230591875bc2f861f990b9287ae46daa0878a25fc30043f1216b104d882fdc2f861f992a418862a817f160f0f678247c3e3e1e4d0bf69c97aae7f1f89248782f642ed216b90fa28e7243e0d733f91589303aa67f0c010fc483294c82e0c290f68858c4674e0bb90ba085f647095793f84a6890b2b27f1d910ba65a4fe3ffe413f2c8785ddaa27f0aa30b7e88c12827f1fff0ee89504c16da51df0b5f877143ffe08ed0676825fc3f7e423f391fd070c2ff64edf0403508fefdbe40f70fc49f1245f963a27063d8781c130e0a47044b8265c485a63df0adc93f7c9faa45df0b3289ec4fb914fdf860082854b7be0a310f488e8d43ef15bdf86009f7242da217410eea9c88ac7bf1f890ec89b77ccdca7dc8b6efc7e2412660a950b3287994aabd45df860087e242da21ed10ba09857c185151df8f7a87714f5be7edfb01285c5c112e4edf85dd831ec3e0e1ee70fff9bc8af5bf1fff256f823b412fd4adfa16f9ed7c83864249040350b7e3ffe0b63067687efcf8920c7b047d8201c2d4e08970ba697ddc70e948dfafaf87864f2be1e770ebb823b4c7195f5f8fff82cfc12fe0c4d2ef385ddc8ebf08ed2a095ed7e3ffe7d5f059f87efc189a5de70bbb833b4a8257d5f8f0c9e57c3cee1577067698e32aabf0c290ab985e747d9d795f86b2829342fd26896a4afc2934db0d715f84bd8579cfa25615f8bce875c44f557e5f841e9f44c19ea08f50b5c82b548625665f8fc4831944f62206aad2fc7e243ad20a08a52fc7c54e01d725f8bc585f0c3b8a47a7382f8309c3c4e092705dd859ec12f60ae7058b85a1c7395685f86a1943da90bf704505195c17e1802431f067a823d4177616d50f83981942e81779f841e824cc3ffe1e2304918348c164616730f3987ef4176609ff3acf832543e2a5b6532725d67e138a178b0be19667cb53e469eaccfc30043b7617bb043d82eec3f760c7b061387f1ca24a08f504da85e8418c2731ea34fc3004e93e1740ad4fc30042daa0cf505138249c3f76097b0f9385a1c2e1a1fc10f5c5d27e3f12471f06138589c3c4e0bbb063d859ec12ce16170fb394494162e0bdd0519823743ba60ce9041c9cc7a8e3f0c01047a85e8418c27235398fc291c19f1531f84ee832543db9431f8edd82b9cab895d1f9505823ec18f609c513755547e5b5621290f5c5147ef5ca1e88bc8fd687c172d591f86158eaf42c55491fa37c8201ae23f17e9288fc2134e40d611f8f8a88d042ff64ffb04035b87e112e0c7b307b5d87e112e0c97330fc31ec2cf61ee7350f5687e109a4e66b50fcdfd4fa262a1ab90fd504c2ced521faa09826dac43f0801194e87f72f83f17210aec5707e2fe21740b60fc7e2410ca0a95107a830a43da2581ebc0fc31c45fd1581f8bae87fc4803d481f8fc4830a4b95a175d12f85007ed5ce15dcbff7c58d410c633ab31f4859d2efdf0d650fff9afbacfdf1fdd0ade9b464512a175ab5f7c7a2c61b20b3b042585c6c14b60bdb0ef1832345d02080d0f8883272cbdf08010bc4983bc2d02173106a48303c2e1e61efa677973bc15ce16e70f7382eec3f760c7b06638571c3b4e1e170b4b87f1c10ce0807044b9373cfb9e0a8eae77c910467ee68eea677c2d9c3ece0bbb063d82b9c2e2e58ef868b9c002d1df7001058b859eca1df0a8737d4583be18021f892c47831ec16f608fb04038781c2e0e0987052385b1c2d4e1d670fb387f9c142e089704cb936bc3c2e091705dd87eec3b760ae706a39223c94ad696f86b283534c09e15b6a8b7c7f742b7a0ac32abc8356abcdf087f36379dada9cdf734f04b18c6faacdf6fcf06b2599be19e20ba90ed882222b4df178905ed87f6c10961e4b0495858acef5e1f48ae37dd15c16dd6c6fad8785cfa98df672f0f3b5d1be1a3e09e1043b591be3f1209330ab996c143d3a08a50bae830a416e20c0123a482ea4775608210bea5debe2f620888abd7c2cec2e761f3b04258292c3c9617ab05d585d6c1a720939176295ddc3bb16dafb5539669a9b5f093333c79acbc163e15d70f2f822fc2e7e0d1f2fbb9c00415ce16e704f382eec3f76167b0f838571c3b4e1fc704338569c9b9e0acd2397855cc995e0d4d36578770c9a9d6cafbbc7858ca995f1f8906b2824cc3cee15f933978350c2c6609f30af9857742eba0c29060085ae43d7217d90ba0830846c71672faa6d9f43a8e5f0ad3051987b0ce69d6b2f840087f7412667fcf0f4a826542b2a1d95056b8287c3c3e15df0fef878f42e7a7001057385b9c17761fbb0ae38769c3f8e086726e785d7c19da7c2f0ab982b4c16ba0a330619857741a861f13048e90c6418e97c2f8eb99d0bc14ee5de90bd75d0be1aca15f904f085fa414ea5ec5060d85674109615dd044d82cec91f17fcfa7e79b73c9ccd6fcf8afc89b429f9f56cf05e29c00415ce16e705dd87eec2b8e1da70fe38219c9b9e089f3ee7c33b4abf66dcf86a19213a9b9f0c01049993b3c2ae65b050ec987a74b84a542506198770c3f5a0d2d0b9685834144217d4a767c2b4c5e164e4eab67c24cc909e0d4312208770c3d860ae70b738279c2bce0bbb0fdd859ec12f61da70fe38219c2b4e1e7b3ca799d3cd552404f2727855ccb24a5b05337387a7418661fad2a12858341a59674f849983534d552454f05669b53ce69f0c01056982d742cda096d043087ad2da9f157326a7c2e4c16c664812ae092a9a8a9f0b6320a75e53e16c60a5f2afd833b414fe724f06a69053e9c9e5b052a129c50c17454e4f856982d74186615dd2773858b47716166d0bf887ad2e49f0b632e2782b4c3e9a6c8b06195713e3f1209330ab999b9cb24a5b050ace830cc2eba418b06145213e1466163305699de3ac09f15f93af35013e1aca55fb0676821fc891e1576bbc7c24ccd552226ab3c7c30043f1216b10f58856c417921f9705078343c189e094f0ec087e043e1e) (ReplayFast.packedGroup 6 0x9351349958b4139a0d55393d622863fba28a50efc8861c187a095513e482763814336b12f8a87e2c18f6084b0f038225c18565c51054463c86f11e1fb111eb6dc863e863e7905ad87d6cf11e23d705258352c2f6216eb0bb5877e4430dab21a4bc87edb964386210fc6a38850a421ded0f76855dc3aeed5211b5887e2c2c960b4b04258792c2e960bdb0f9d8236c7cf2588cea90d6b941aca3e79367a82b15fc418521aafd8350c7cf20d5b0bad8236c10961e4b0ba5830ac16560b4b18d88dac55c4215776f10bf8863f6e49790bdb778861aca0ac5253f955535c4308533d5f858cb1c430b6d0676823b42aee1d777310df124cbde0c7b3d33618862c9a7de6fd10c356c2eb608db04258792c2e960acb0ae5830ac16560b4b2b37b30841861a22186b287ffc3dfe15ff049b82e3c2eee15f90b269c85b984322953aab63087a842f42185f29c95b68433e79373375086d0d65f931d829a4fb48431fff0ee897c5418f608fb04038781c2e0e0987052385b1c2d4e1d670fb387f9c142e089704cb9809523821eff0aff824dc171ecfc0d7e0fdf041ac9cfc1dde087c956f81f7c18b629b0a36f831f890fff830a466ea1ed10b18825bc16c6593edde0c7e241aca09330fff82a5410ca1e650b3282fbc2ae60c290562828a54b820b6d06768e4ac3f7e38751ceb8825c3b261f9d0b1987fcc9b7e1e0d22ef858c34b8354131f3c8356c2eb608db04258792c2e960c2b059582d2c4e8231b11b588bb9b2383a641050ab25055d820bd96f6090f8d3c81dec185b69504c1a86c140d760c20042f12e2c10458832c41a921f8f0b2782c042feecac105b69504c7cf2ff8106ad885c46845cac1b3ff9e82cc3deacc10f478350c8ebde2c1fa6099ffcf4160b8d56608350ca82608ed3077947c35983b6811b35bf2041465f4c185b6877b43dda541305a1a8e043fba1e337ca0b830418260a130b0982dfcd1c609f10bda8dac43b5a3bb10625783063f121fdd0f19824cdba820c230511822cc2afebd410b1887b44185216a50ab99ed8c593a1ebf05c6828d57a82163106288263411360c9b054d8212c14961e4b06158306c18960d2b0f4d8216c1a763d9cdea0d64842adddd4186b28f9e59f020d5b046d9e23c3bd2084b0ba587ec418560b4b05df8dac443ddf9418bf78207c13de3e7967c087ec4f11dc94186b282b15cc82ee412a098350d828217250ad77050617b216b90f8382eec3b769e41b24098efbdc830b6d04769e82c171a60ef0af782f64b5c663bef320eba042feda6418fc4824cc152a1ea50432879942cca1573061482e741452824106a19504c16da7a0b0aee82e353b01824186b2b760416da1eed2a09be104158a0b570bf78207c2fee15ef1f3c8e9e43b620ba904c8856bbf08308010bc4b8e0411620cb106a487e3c2c9e0b010bfbbfe04f2c60b6d04768cd3cc3de1e8effc0cf9e416b60a4b05d585bac542a3562e7c0c2db43bda1eed2a098f9e41ab6175b046d9e23c47ae084b0f2585d2c2bde0bbf061582cac16960c7118d88dac4634a1e88f1c0f0e054703632104ab70e06e3825b630ab7bb605bb03392b634067606cbde20eaf6c0c2db4c0d2280f2a09636063fba156f05b7856f3ab0308010fee87ffc12320d19058c8315c2cae16f704fb82b3c139e1e2f069785cbc3e5e0aaf0b5787804127a1f3d0bc5b0c041a861dc5434099d643b6dae8185ec925e4c77d8e8185c98594c1065b681a31592a9bad031f89049985a942fe64766e340c825cd95d868186b2877442fd2e301554082785a501aa8186b28f6d4158a1f4f0432a8a03a503828104328f6d545030a9538eb85b1b05039c810fa77f2063c2e0bbb0edd8b05b39030b4f4d8085c943f12093305b1ac20418f608070b6385a9c112e09973d0582a543cca16650ab9830a4173a0b931c6887d33610317890fc487b9c1a2e4fc50519820bc2ca60ced2b3f85c5c152e0bbb04bd8331c140e0a950f52859948dc617850614833c42dd60a2905259664336030b6d0f76828bc13e21e8906158212c15d6757905c278c0646827f15040370c061acae2016e0085a2c19ca09e505f28205461b263e7059d85cec1176084b052585d2c185617eb060d85bac12761f2b0ee287e352202b10104f095ffb62031e1904f0876db2203178967008786446821db7216c820c4105e0ced0f44be8041311ce01ed0087744106217895d00932b42aea1e8904c482355f4030c691c986e80616da7dfeed00c76dda40217cf265682db419da08ed23ac820bba40367ff06a69b9fbc4030d650afc82d3c3b6efc018ee287864c641dc01a73f877143f1a77ff05b6877b43dda082f05178fb74bffe0d650f19828d412ea2349060d8586c3c363d0304258792c1a960a63049582cec3bd61e2b0f59823cca7fe281cafffc27843b6e0d4d3ac65dffe8ffe57ffa1ac876dacfff0d4d19a751ffe1aca1dd10bf482784fbfe61ff29ffc2b143e9e497905a75f7fe16c60ced0476820bc145e42d93e24933bc18f616a7044b8265cf41660ff0fa6587fe1aca1e33265685f3cb2d674ff327f828bc4b320a3504ba88d241836161b1e818212c3c960a6304f5877aca78a1fa539a95d3fefcfe0a2f327fd33bc81fe082f20ec90b6418f6089704cb983fe88a20b4ea07fc20f43d9a7b7f0b8b8225c17760c7b0f0b87b9cc11d7b7f849997ddc82fe0c7b04cb8765ca2fe16e704f387eec2cf61fc704338569c159a4e6f0ab985674114a0b931c6882d3aa2ff2441160b9c00282ff1ee72c775f9fe146a09f114cc5b9fe16da47eca73fc7c54af322340ab3fc28cc2c6670010b298ec6cd5b20a2ea53fc7a2418e231a4a93fc7e2412661e9d04ce8ca22b8ff09150b8a82e2c580217170f8b8225ce94e0bbb0fdd831ec3e0e158705f38311c10f67442afdfc566471096fbfa83382bda9f7f1dd133215defe3f122b5d1afa8837418517bbfb88f83592b77f08010bc487cc411626e0b04db58efe100e0987052385b1c50524ce4a6dfc20f416c617fd05d1596fe5006086ea2dfc331c2d8e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a573d08225c63b18ed18fee8c0ac744e2fcb1c95831ec16f60987052385a9c3ece08973d05a6544ce5e093f06a19479c2c7ec4d14ba88798c16a222b10fc58312c2c96084b05258792c17b60c9b058d87cec15ea30d904c682f8c2e6aa350e268cb05c146616330b299456cd91616ef0f1f827c586a222b10bb0829841896094b1d4a8292c1a9616eb0bb58c1cc3ff21df8f7a8c220d54a1af518618820c44c820b110b8885944514197518fee9564c3cc60b5104188572c3f96084b0ba5831ac3cd60b3b061d826e4c4f630d9044182f8d46a308fd28b770d46bf8a5f93268a8212ce67e9d518b158792c1796083106a887944eef5b551a68a94e4ce67d9551841e9364c1265a551a4dc8575dd2a185518bf187f8c11460ca3185766546cbde5014f4a8d4ed4cffe65ef049fbf944abf61f6d0f1f987c485b2302b17e59384bfca30d435710b794660562fcb1c95831ec3ace1f67044ba59436ca30d6505f2938532ca31f8925538b05c11920a331b35aea441529da518ada878e5d4a31e794cf06a9464f6a228ee528e89441a718a51c2d0826dbe4a372e52aaa6c94611da1d770abf87a3d6821a251a25395ebb84a31757040785b3c2c3e1d9f75c88347c8fd21dd10b269d1bc60560c7b3d05b7e45d0a20d650bf4823b4abf6a85106a1b0143d0a365ef054f6a146abf63e7906ad8236c1096174b0ae5830ac16964d8ae028c3594158a1f6f3f5f9639bbf230d65044f85fa419da55fb06a18f9e41ab608db042585d2c2b960c2b05a59362c158a1f6f3f5f931cbd72343bb0fc4824cc2f865f1517e58e4ac582e45b5063d858cc3ace1f67044ba5644954e08c91b3582a542e1615731cc59efdc3b5d959184999b1843b264e7928fb616463c72a410fcc8c25dd73231e4d230576646cb7e16eeccc8c3004107a0b950bca859dc791e22e8d8c8c24ac1656084b0f258572c2c9622b12a2b7fa4692be334506ad85d6c11b6084b0f2585d2c2b960b2b05a59efeb2d230d6504fca36834d2308010f40b56043b9dfa918f1ca0b8375231e6510758a51b35230d0b05197aa465e961679063d8761c190e1fbb0f9c87dec158e16310bbc82a5305230d651b5885c243f160c4b0b258252c92c2084b05258792c1a961fe50fb282f6c2dd61f3b0bb587ebcf7126c48cc48ec24415a676090fd3a224617761e1725876c2474e221faf4848c7e241266f71105dd85fec2e2e0c290ab9b9c443b261e9d05638b6841a59f71186638769dce22527f26ea79c462cca3574d388c7e241aca08c905148267512221da705d385e9d02220bbb0fdd831ec3df617fb0fd385c5c158e17670f0387f9c132e5b050604855b46cd65425054a936fc3d4a099105d4876c5e2221fe52e348212c18560bdb61f0998246f621f2ac488c2dc41659f1118bc4bd8443e920cf10444830ac69de591ec088c769c174e17a705dd87eec18f61717048b97094b609f6118f959281c2e9608bb186c7984615a6760905198e91c3f4dfa11840085e24f11e1e89067885bc49de1ca118499823b419da0cdf0fafa4846ec12bc110bee834b416ce1d9313ac6f04612661e9d04ce9b43c2ae5ac11842987d7b98230b6d0ef687bb5ba81b41186b2857e4fbcd941186b2857e4c5cda41184e2a6783882341b51c4d9647cd90a0bdb0bed820ec10960a4b06a582aac10360d1b06ad85aec195615ab04758336c15760beb45f0a3f841acad5e10f1963f862f120d650f1983054e5b615a50ed287d24b4de1eb30bd887c74130a0c930454946dc14098be186b287f7410c6324b0ade83494192672dae1f0c5e241452099d04c8999bc3e919de1859d87cec10961e4b05ed85d6c7cf269daeaf0c2d941a4a3a670f59697863f120b3119ba826a4ef7db9e186b2857e50c4199e186b287ffd05c21ee9064ab8c043dfe15ff049b82e3d65c217770afc85934c5ce1fff04f0bcb8416da08ed04bfa2b85cdc20bef7d10ad083cdc30bd90ae99b99c3ffe0d43051982c5c2cf60a87045c87e6412dd8ae1fa1083593e5c38c2106b26cb86be2a3b7520e164b863dda400ef170da1acbf263b053c7960b86100217895210a88842f1684e10ff082cdc196ef4e185cbad3862c9a4e671f3c8356c109615cb2b37613861aca1fdd0f19b7984117a082306118288c3f1e0a3d069e82ccc11661f770afc8593582c2427b06a18359413c217e975b097e4c10961f8b6db0877b43dda087f0abf9303ca72654770f42979bbb6c3d5610656bcd83d6c30d65056285fbc92f2156ef9b0d7e4c10961f8b7ab085fbc17b208655140b9e842da609d346b0821fc981e53932a3b6358700c20932fab0c7a155c425e6eeab0c55fc99de400f307782f742fba501526bb83174123a6d0f227b85a342b1a4b770514876d41aa228a105888e0e382c30b6d04769b1bd54c2157eef30c35943fba1e3346d08304c142616130f098593c167a0cf70afc8593514c20b6d0676823b414fe0b7f5530df124c1dec9a0c530c359413c217e955d09a38cbf2655fb04258350c12561dab057585e6dd0c2081f3c9b856945c820a297c3082dfc99de400f30779b43ca029f86184f8876b460e60d3504ec7a18612660bd90432a8a05cf4215d30b698274c16fe49ad053fa018685b259250b198785c1a2e0bbb063d87a1c108e08170b8b87d9dad021572f3d0c28cc3c2e0b1705dd859ec2e8e0a873446824141171aba1b2b5835939743a28125c187c94114a0c7b04038261c148e08970614856e42ae67d83047c85b4c13a21769346b636861002178944d087cc4116209b70b26ae6850b432213138296efb73430b6d0676823b4151ee6210f477268618f67a0ac4d0c3595964215f90bf287d942dca15e50bdbada8416da0ced0476855dc3aee7c49063d9e82ded430b8d30776da8775421d770f76957ec3dc665ef3d05831ecb11dbaa18400aac8413e2b7212172957ec12ee1ded0abba3c8581424d150f449cbd418560a2b10828212c14960ae30ed5855ac15d6179b4450829c5f14209550b49879d4bf7e234afc50c7f742b7a) (ReplayFast.packedGroup 6 0x8590c524e41257712d248d924f0e246371d2498600820f412667a0b063d8321c168e08c705e38269c3dce0d171ce587c6411320c9905c0821042f7a0a7d0ba785f55c0920acd0b66aa8c4abfad0490ab98fab416ba318b4758741263b26238ac824c2edd2d21e049ddc49e82c18f60c870bd38319c3dce0d170600820f4126639cb0b8c87c6411720d432afd823b419da162f4908830bb77130c01041ea9a250b1255fb0476833b5d4a217190f8c830bc2c5e1f3961c4c7c1c110e0c87054382eec3f760c7b0b3d85fec2f8e1fa70b8b8771c174e1e970fb382c5c9b9d858986a18f9e41ab608db042585d2c18560c1b05a5a3425a311b1898476bc943a3130c01041e824cdd4a217190f8c8226414fa0c2f045c8321c150e7b67063d859ec133a2367058ba6a4451cda6899b5887e2c2c960b4b04258792c2e960bdb0f9d8236c7cf255fb0476833b5d4a2162f18dc85d3c185e0c87063d99823b9130c01041e82e542f2a08550b6b8243c2c3e0bdf062087ebc2cee5893470487bd4189a16096284a4224abf608ed06768337c3ebe82914404642262f12093306a18f9e41ab6175b046d8212c3c96174b06158306c16560b4b1b58a34243ebec30904768337dcc2290914088828a4133a0ca515b387d24165a15730ed891f0c11120865067882bbb8613f2517d0887a2419be0aef0fb885c9417b215d326696342610020ced052a9e23c3d120a7506388a2bb8a137a0b063d85e9c18ce0d1757f8967ec1a863e790519858cc1ab6175b046d87c4c10a6084b0f2585d2c3ebe0c2b060d8766c16560b4b70f86382616be3f9106a68d8444f1996098600820f584a2de7105ca85e5410aa16d7048782f7c18820c7d610482e34f4160c7b0b1387e34ab4a095ee104e5fc4abf616096a0482d7de8127a0b57f8831eceb4a095efa04c353511e21676ea04c7bd5ec22496118d8adfc411da0ced4a088dac419be1f5f0b3babfc51013bff105778574ddfe20c7b040385c1c2d8e1f67044b9b07b7fe30d650f4282b153121eff1868b92c3b5fe37a0b063d85e9c18ceca10dbf8d801c791e220ecbf8c350d4de27a0b063d8589c2f4e0c67068b875d41466163304af8594c7cf20d5b05ad85d6c11b6084b05258792c2e960c2b060d87e6c16560b4b5608820041266ca111b58afbc415de15d30b6982e4c19be1573051a85c5c14ea0bbb06aa82d9c13020bdd0f78831741759e1f1852abbbc419be15d30577afbc7942236b118d8b7883dde308010bb68dac414ea0d3504c0831c474f20b1d051669bc701e21677447882d7d2822095f6478b33c43eea0c270b138789c124e0bbb063d859ec12f61617058b85a1c146616b90fd78774c2c8a284ce678c24cc3eea16270f138249c18f6167b04bd85b1c162e16870519858cc3d72170b058282a5391e3e6115878623c63c9ab41104af6c3c72822095f049987dd4184e8bb10f13603c610021dd106a68f23c16be0b430fa18f9e41ab60b5b0bad87d6c11b6084b05258792c1a96174b06158306c3b360bdb051d8326c3f36093b059587cec2b360b4b186cbe5c43ebe0a5562b8833346d6231b10676abf0414ea1e3504c0831c4925a082d068e87a4b8ae3176d051ab3ec3f2e309331b58a45c419bee61140888ad9c2ae6171705dd8785cb1cd9171851a823b47b3a0a7505318297472460be2ef38c3004107ae2310b8c87c6411320c99052b87bdc115e0b81042085ef414fa5efb05c6a3ec42c5e827149388350c11720a870b3d82c5cb1cd9271aafdaeec4169a08ed05e7609c6185ea7b106a1822e43e0e0887064382a1c17761fbb063d859ec2c2e17170b3385b1c3ece0b170519bc1c4176eb41105e7879348d12174ef838c3534169a1fcf05e7829547cf2176d051a8356c11b6084b0ba58306c1696cfb19b58829d31f63e3b10617b9ec415a6d13153d879ec7b762a7b1aafd833b4179e0b4d5dd8d801c176ddbb184998350c11721f070543a2ec61776167b0b8b82c5c7b4e1572f1d8c7b341aca16096cd8856d4169a76ab05db85fa4fa2e795f06a1822e4190e0a873db3831ec2cf60add2d8282c5c15a60a32ecd8c2f3d95620b5d0569b44c4dcce0bb74b58b3ac5a46217470fa38231c17761fbb063d8331c16ce1f170b839b07b9d63358b4758c7bec108e17c70fd3a18c32d6317fb0ffd82eec3f760b670f0b87f1c10ce15dd0619858b4e69dcab186b2824cde26208cf0562b0cc5e662165316c5855cc3ae61e9d0ec9858cc1a866e6705db835343f9e49611ac19b9346d62f0b10bfd82eec2b8e1da70bea834b43f5a5b05063d82d1c44d9f0b1d058a5cc4174e1fbb04438c6e341630801062a85f542cea0bc70b1a99fbc3c6a0c7b04518260451ce77ef05148952b2e631f89069691d243f5a086d0636876c4b60af111063d828a418ce5b4906147ccc612660c330ec9855cc2e2e0bbb132670cc612660b630f0b8245c1a2e0bbb0fdd831ec2ff60847040b85c5c3b0e17e70f4b96c142ae6542506b182fcd68220bb706a6833e417460a310fdc7c4c62ba6c1316898c350c14660b1718d3822e382636e6705db8353410a6392706198785c122e0d1705dd87eec18f617170b038771c174e1e973237618c63f121eb50eb6830242ed21f690fbc6a8c62e2e6d0f05dd826746459b2318526bfa43a46316d3053283513c463da516e1882e34109a460b29da879dbb863a5514ae8bb0c68c1617c30f26a30c618021f8904998e4ac60562c17063d916d42c6608974ac8b7944954e3fcf05698232415ce157314a382eec6d960a6d0f838571c184e1f750f5c8588410699fd186b287f743c6617e93e8b9c25cf2be93d157a888ac43f160c4b0b258212c14961e4b05ed825ac14d61f3b1b0a826e47442ef5128b764f463fba15cb0fe58212c2e960c6b061d826e46c2a3a2128b782f8c11060ca318c66d7463edab550eae8c7db4981d95d186b28575c2e1e173f0f3b85fa5e3a21ec50f7094294814a5ca5186c9a95be3a30d650499a3b44158a16ef043282f64c00e0d4325c1a8a0418f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac57d0872866169a480f410c82314d0bdd21986b287be413f2a410d10cc30050032083cc10cc3005c032083cde0cc35941516168b0f458339413ca0be5040a8c364c7ce0b3b0b9d87cec1176084b05258792c2e960acb06158306c17b60c9b04ad8592c2eb61f2b6ff4780664d020c7b043da0066190e16270f739fc4bbfd3083d46f4879f43b8aaee9047b87865cfd21f3f1f3cbafa3cfd30c010be182d3455020c7b043d8321c2c4e7fa6f5f4c56d46d62d4e927b3831fc11dadde961f4826fc189afde8e1f4c5a74f83a17dcfef4c200508521fdceef4c20043fba0b8d06a6a10a4137d8de9840087f759dd2eee90ee8878643b8a35dd2cda8785c1a2e0cbf05dd831ec7cf236b16a7485fec3ece54130b3f823b4a0ce5667330382e343b7e88293ff7ae0a3ddd30af75774c213571d1cee9ca74a4ba5add2b6e98ee2b35a3add3e6e96e1465ba6c00e1676f374c3004107a1f1511a085fec17760c271d1382e542f2a095f0b3b9569445620b8d3e7d64ba62b6a36b16a749643d59d21dc566b4859dd94d20b8d58546b3a63e2a1e1911a0859dc85b21576ea74c33b49c2994e98b71877159ad2b9c95c74859dc744db8e9840085e24fa2e22b10618820c4eaae1e29192099f13a1d30c01041e87ffc168217190f8c832643cae15f70f67824bc165e0caf04d782e041082a56906a1acda42f161dc56db4beda6117249575ce476da616da17ed0ef687bb4179e0c2f73e4858bb66d308c506b285e2d1ad21fed0f7682b14119e08b90f8382eec2e8e17172e3e735a63c32cac8c6b4c58242e9e172565648286410323794d2b4fa5a42f161dc57b3482e359e921e195dd87a5a61aca0b6d60b485fb4179e4fbf05db85fa413c2164d7170705a61aca0be50bf682f3c9f7e0bb704f09e3cb5cd328d5049c9024d94a1f66986b2a99a42bf2cac90f0c82edb4cd39a6905dbba9a4179e17c32caba582334d31e192f7d7a9a72c121ee94ad4729a618021f8942d4af6a417c20a110b0887844122208570b2b8235c3dae1f370bc082b25ef521e15058a82135c8d2b4110eeb791a78d523ddb063d82e1c148e08a70ff38225d20d2a6a96434c20f412660b630f798300c2b4590698499afea5239245b50ab98342c15f1bfa98f0b82c5c1776167b057382a1c3c4e7e5efbd4ee7843bae3a550be1bfaa4107a0933152d833d411ea0c7b05238799c3ece08971ef082f7413e6092d0ab9821743e160b5d37d28250c19f1bda9ced4b2b23bb5329a51ef0676a6468264e50503831ec12f61ee7068b82a5d8b5195a98b26a504413c27c36e2d4f86a46a8185a9ecd485e5c3c32c1a8ecd4f06a53852234132728281c18f6097b0f738345c152ee1a99220a55441465c1a9e564997f42f2dfea9860087e252d5209b10f87877142f861633048b87eec1a8ef9c8cb54f4aa58d521dd6d354c29e41aadc6a98ee2b67230d53a6915054baaa43dae0d0f69547aaa715521f0f0eebb4aa3155392a905f087e5da5531dc56e5464aa739521f157e5485cc410aedca8fe54f82a51952dca99aa0ae72339531dc57a54b82a5c4628ca98627ad043e95308010bc485cc43e6208b1042b87e3d0b4261ef59286e2a751521731042b877156151a8a9c8548771561521f3730036c2a6abf665ef5928642a6189e728ef054c7cdd6821a0a98b5b8253c3b8a354111a0b9b23be530d650feea14a43df209f90bf287f942bca9c297294a9a45b65216bd0b5b8253d0b2208beed94e50a556520d0f6e146aca7e6521f974594e16442badf329860087e243b8a65ef6da485ac413620c4f0f87856dc131e0bf706a68323c11da638d06a1858cc43163321048b794a611ae0a0f042fb70a30a53f129046b8283c199e0a1f042f821dc3c321dc561287c4a61002a69177148320417c21f977de48575b02535703048b9920c3f760d47327a7b8a7ac5216b704a7833dc3c32b6298ee2b9b23ac5308010feeb08a43d2a09950aca87b5c3c1e0d0f0aef824042e021e3d0b9e829dc3c320d4d06af87715fe920d64e114e70a5a8521f0f0eebb70a63b8acac8ce14c7e243e2a0a190f0c820642f2e15b719e3750a7c8529429e21485e5bc853fbc90adbb10a63b8a7dc8c214e20a410c6b8298fb1856f42caa16750f1a9dfbc130188298bc487f743ffe1de30451856f42c6a7fef0b3a835742bea7f04efe4c35953bc241b56208820ec3cc609a530338352c124a238cf3e4e3c847cf1a7c98b988215c2e1efbc98ee2b69437793178906b2878cc2b9608ab0af5832eca8ae22b10b258792c3e768dc905b2856943b4a72db0fa487acc2ee617110bd8822a31b93178906b2878cc4e020c150f598249414c6370f0fa47e72647160bf6dce4c8d059591d9c98be1858cc3c2e0b1705dd859ec15ce0a873df38355b2393093304f987bcc3e19c1c98526ad74303930cf115957fb26d9460a94df64c281c744e097b054b980935d931fff349f82cfb1d9364e51fad7db261856084b4ea875b263e2a600ecb64c212c2ad5e6c98feeb2b242d7a1ebd6d28822fd559215bf0f269014b55931ef552a472b2610020d650feeb7d259e9216950f4a826542b2a1d95056b8783c2b9e0a1f0aef824042e021e3d0b9ea53242bf25c84ca64f432414eec8c95cc8835943cbe36e70bf482784dd8a0d4325a2723261aca0d5f052685fa4f909d0c986b2926e4cffe1e5f06af83135fe937c85040a9cc3bbe93091906678273dd862a690e7a4c35952c121ef904fc857e42fca1fe50af2b7225b69216cf21f4821dbb693f54956a4856d59492c6494824a16441802083d0b8c87c6411320b810fe785d3c1a9a1d913ff285c9476a1ad49e2a482eddf3221e76faa4c7bd53292c54905db879dd4a9317c346187152772920bcf05a69ef53729349b936f4821bb329315b50626b29258c9290490600820f5d4a217190f8c87bdc10820a7d0b04a29256c920c2f0676957ec1a864a935344a16236c931ecd43249e82c18f608270f5a7192614aefa90c324e4125d4a2d18906a1957ec11dab2490b1772926115e) (ReplayFast.packedGroup 6 0xc4f0bcf87bfce4be1ebf0bc59297c2f1a15c51eed8e954bc4a0c7b0abf87d9c7bc28ec905ee8247410fe0c5d0fb6957ec1a8608f5067a830d418aa17f5104085a338cf31dc56534619e61a1eca68fd3cc35943ffec2b90afcbf1e41a6e178f0acf85ddc12def0b9063d823ec100e41c32f218e32bf8f30c010fc4b06e53f720a110b08878443f920d570bcb878c49c0e1e190bbd87dec11f60cfb05dd87eec18f6167b042382b9c102e1d870b1389bac11ce7d13047a833d42c2a0d1546dca62e417b99fb9e2dca3ee43c3215b770cc63ee63f12a5b9066487b2417ee15b72703827144dd60c7b047d82e1c2d8e1e670eb387d9c7bc20d3105eea8ee53b7220eb1aba68ee612663b6b042e82a543be60b79177a676e612661f67044b9744c7bc18db9841e823e416721fd9043c8280c2ef9a5b984e29c05b8b731f8904998583c2d9209c90ad987ecc18ee0baf785c8786418f6d499047d9f44ca4ca33f4e0dcefae419ae160f392f6fae7ed721e1905cb829dc3b6e17970adbac663ed73e6b9392f82fdcba3e15b6f35cc30043f120a110b08878441aae1797150585dec3ef608fb05dd87eec18f6084705738761c190e553ce15cc30043f121fff565c829043f92a3d9069b6b2e63ffee0b95c5c85e3c2b3ef0b9063d8225c138a60250be18e4ad1c71b8b9d79cac2e5fe7198b9841e824cc16c61f0b06218358be173087b6f9c6c2e6181e0acf0f0fba0e3c1731fff0fcb87d5c126eff39f4ec9b4956c51df398f73b00e33e730b8d459cabce63b8a44bee79cc5f64655d8f39849982d8c194aa7391ceb85bcc2b45a739860083294132254692c946ece63cf6715f320b66ce6aa3e083cf59cc201ccc3e0c06e59cc30b42ebd8b39860087e2546720a110f0887714d21da3398fc48359412661fff629c82f14184a0a250fab8303c159e1e1f0acf8297d4fb20b4d0afc831db8a7399390bc58771575b2085f672c664e61aca1fff0f7f857fc126e0b8f06978267c3dbe1dc57a1c85ddc2bf2ca39064a85f0c7256302b063d8225d1c732c170b19828cdac7309334aa882e4c15ce157305dd8334c3e0e1eb92ff385ae3d47309f10fb6b9c639473600706a1a50e3e4730d6506728279417ca30d931f382cec3e7608bb04258792c2e960acb06158592c3e56b8e8fa1cc5f0d7d9241c34a1cf3864c04a0933365193f54f57e1633051982e4c6f55e839c7ec834fd0072f69905b387d9c17760c7b0edd82b9d80737d13510c600e6171a0b4d0f2682ddc157eb2310b04a7f451db18fd98fc4824cd97b20c25051282c7d4fb31e390bc58771557b20c774cec8ff2c2c328ed8d5ecc78649fa9cbd9f9ec85e2d6c51f3d9864a87c55f1b1d3d98f1c879e51db1e3d986a99bf9b47b31dc56cec70f661802083d0fff82e542f2a091f0b6f8277c12be16090f1ca3b650bb20b5f0f2685e2cd81e55a4c2ecc5e2d6dd2b1d90b3b767662f16ca68ccece276593b1e9d98f8a98c15cd31c9d98bc5ab96313b3179f205fac766149a9fd0e8ecc297c15fe09c57f6c88d042f16e6c8ff6cc201c180e0c7b0b3d87b9cfa265c6f1bfa63b661acacf59046285794158ab8d96d6c8297c15fe178b5d6cfe365cd91dad9841ea73643bde17c30bc582f643cde1f99045c87c1c150e0bbb0b3d82b9c162e16333822916d339b31f890499b1364184a0a250f1285b2411de178b3ac3878655531c4d98bc5a5825f1b33a2711a06e3661802091f0b6f830fc18820aef043282f642f1617c35ce4a5825f6d217fb04038206417760c7b151c8785c1a0a1632e7acc3004107acd5905ca85e5410aa091f0b6f82f7c187e0c41063e8359506b21e1911a0859dc2ff615f905dd8309cf3261f7505c68350d2dd1835986b2a6644842e15f9052685e2c3b8ac208e6aced56414be0aff5ccc6d5661aca1fdd0f19a9a65ecb208230611823fd1cb21f770afc85fa5dcb2611f2b3287afc149a0be305ed830ec1096174b0fc5824ac3f967116ef2cc31ed3cb3087b34037b9661516ae598ee2b3966744eb9c8c72cc7864fb0df6598fc4824cd73320c1d050e857242f66ca595d2c7e9664d667d12dd2cc5e2c2f861dc50aee8ef84ff85ca59860083594107a0b630f74832543c2a1f150f0c9559416ee0b8d0f26857e4157e709758c89f45cc00e0d433fe19795c72560c7b0b298b05c16f60a47050b858cc3e26cf990ef782f6413a616b906b187c1c2d0e16f905dd825ec2ba20ae7049385e842efa1e030fba73e662f12e3993f3c9515ded9215cb0ee585f2c10960a4b06a5876ac2ad60aeb055d82face5b6b7190b78833c4542acf190fa478e661aca22b10bb0829843f160c4b0b258252c752a084b05258792c1a9615eb065daef242dd61f3b0bb59cb6c3bf27412dcccd847c3b8ae6c905458b004a1ee089706a19008b63330d650afc87f95fd31e1998f8a878644682491f0bdb7fa679d3217b72703a3a643e2a491f11a073a663c32ca18c74cc77159e91f6998fc4824cc183a0a1d298f79a66192a64e4d34cc7e2412660c250b12878942d9215b35a4caaa67e5321f1f0f26abc63e5331ef50be185e2c3b8a392b18158b05c18f616330ebd82e1c3fcec86905d7829e410f208590fc86d266169abf18ea4cfc2643b7617bb320b82eec3f760895053382d9c2ace0bdd0bee82375a132085cf84cccfd47c22a218e84cc20f43b761e7b05dd825ec184e15e730e26fc675e321ef504e293ea48609af19b92f87c7b9e330d6505b28249441a9b71986b282d94e9ca5bfaf38cc20042f120d650f19829c415120c2b0515858ac10960a4b0f25824ac15561dab05758356c16760cab047587fac17360abb0ef58cd14d776991905b2876942b4ac9190f5987d24e126171d05499beec145a09c10faa664662f120d65408c878cb92330a7125f3624663fba088305a983113a233372d2d078b004fa2609c5730c60466182a27011796824943d6677373bdd87d239c330897064b831ec2cf61ee7150d8dfd3cc33356d1cb69ff0c18f608fb0403a9783b43331b11b58ba8661aca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ed04f68567c2eee097f6d9287ba46362092b042582f6dbc49db258fffacb853cb20c7b3c9fbcc93164b761f30127cc962d7e178d670274c9612661fff0f39827fc11ee178b0bf6877143c32e7e8ce92c7ffd7b0a1f7ed692c24ac1656084b0f25830ac2c96733eca92d57242e8e1f4705dd87eec3c2e16e70f8b9678b324b1fff58928277c3efe1fbf05f6afde3624b17ed6892f0f65d07191258fff82cfc12be1f3f069f87c3c197ec824ef12f79643ffe793f20da85afb9c4b08b74ca26389612663a2504e99697c1066327505c98258c2ae58625849987e4c12b208330b4285b4c2ee215730b5189493e44b15b7057b859dd984a15b55ec2688963ffe1d8f0b6f87dfc19fe16ff05bbb3094a826bd84e612c3595804a095f0f9f82c7c1a7e0bcf0aebb20942bf2086f0f3b87864abf6d3c50b6eb4b13904b8fd969e282e3498de0d4d0b1fb8097ec2249617dc2700969f7e9bc55d629dd9c176e0b9727b382ddc2f168bc505c6b48643b8a42e504bb8d60ce51a4377330e855d41aaa1576cde2c35942bf2164d27339b99b178bd3c52afd87c55b3b1d3c5840085e241aca0b6d476285d5c101e1d9f05248347c9f7e08770afc859343dda1ded2ac582a7c113e1ef5151a8b4d42fd209e112bc8306c1436161b0f0d8212c14961e4b06a587e2c1736165b0eed82f2c3c56566f6ae882f943ca209810638b43131d8b0d65496287be413f215f95d62a1b14163edac4c362d504c18eedac4dd62dc87c12bddac58bc5b2b143cee0bb7520872b163c3254133dea9538410ddd2c584e29d44b258bff450b878257c163e0bcf0b9f8575dd18a1e770f0ca23143d9ab4c50f76824fb698b0d65065685e2cf85a08c5056285bbdf18b4b83043282f6492f2f604f462c35942fd2f0c54462c77b43c7df0c5a88f9b6ed6ca1d0c5840087f743fc60c3104e08e90ca27dff45e7a282cdd5e8a1dd10b26909eb5e8b54130fbb73d161002178927dfb9d15f68a1fe17a7079d16100217890f98822c514a1fb45e874a8d143bdab9450abb9dd9c3f1ad34561a287c55d4a1d34586b2857843d8a470ed1a2ee5142cedc3458bc587bb43bdab9450abb875dc3b8a854510828306c2c36084b0f258356c16761fdb1250a67830a8b36b11cd0a1383728b0d650bf4a56a3328b0c010fc4835943ffe16410f2082f84142216110fe48215c11ae0d370f9b85adc3d6e9a4505b6b69142b6a4fbf0bcb87bb43bda15f90b26828dc106e373504f08c364f1e5da458bf68775b348b0d655922857e42f2e1e197922c5e2d8851b245d12282e343f1aad790eeb68917d88a17d75e22bf1177ef21dd6de22e8f65b88b0d4d705485e5bd88b1ef57b0892585f70a15b5370ca50442f160ced041ba8f6410a6df28fc22c7e241266884506128289418ee178b55ec621162f160ced5674877158352b6e958546811613ae0b0f048f85b7c147e16774fc2c5e2d6dd1ef85f3c28275c121e0b0f0bef828fdaf0b095f4bc2c5fb587b1e785fdc28563d8f0b084f43c2fda142e1dfb858fc4aa6155d0a09330bc5b4e142ce608b70f9f85fb5e9f1d3858fc4b0e141052f6850eeb70e17bb0a16ff069faf6162fdae838eec2f53e416da17ed0f76877b4197e0b1f246f9e57c127e31b10f1fa66143b8ace0506b282b15b321998586b287b156c09a98586b28279417ca0815186c82cec2e76084b0525830ac2d560c9b0fcd824ec3f12b6855742c5f24149e8e858f87bda162fdabf78db42c20042f12b2850eebb0a1416da1eed0ef698f0c127e7d170f1f953949a266d4d356682603650b1f890bf6b0a14105208b75fbc70a1731f2b8f95e0c7f2161aca1fff04ff877fc1a6e0b8f0bc782cbc2b3e09df0fbfad4141516168b05f28205461b20b3b0b9d87cec10960a4b0f25830ac18360bdb0b558326c3f36095b049d85d6cfa2e17774e82856d5de0b08010bc487e243ffee4f905b6827b417da63c304bf87efca9ca4d130ee285f0c17de45bf25c1831ec100e41c3365182a5418ca0c29051487d2415e20a8906609b53413019d058fff82cfcf2c636b10676823b5fbd1b505d764856d43ffe795f18d885ddc3ffec2f905b6827b417da097f0fdfb2417e20a1f15391f7c4161aca1fff570282314158a0bef25c185f0c18f645bf044b98094c37e096ed702ed8159c0b41b523e99fad3ec0b0c7b31df6d816593659a3184da1543cc0b083d0499b0be5d3f2167d049182c8c2ce61e730ede87ef5e9f2f2058ada9b865282208f70bc5b2015840b0d650676823b4158a0c7f0ebf87fbd59f208530ae9ab7e4122e0d1725338267416e21f250fdd831ec2c0e1dc705d385a9c6e7238aae402c5e24636236b10676823b418fe1d7f20da8e67cdb5e0bdb0425855adfbf21fef6fe4877e410a6ebf906198594d37f21f49051488d9c3ade0c7b0b9287e644b4d9bf9c0e483593d7f31e17048b8345c17761fbb063d8591c1a8e23670bfc82dc43e4a0c84fefcc574c10ca0bd9047ca2244108dadf9860087e24e0ce0c3306148785c3fe2175d05dd8341c2f8e1fa7240f875b42b021eb4f4fcf27e553f3178b3154727e6107a093305b1b53e42b6a6e194a08acbe42f16de71048985c4c10fa1db31aee82bdc3c2e0917068b82eec3f760c7b067687a1c102e0d4705d3859fc1ac6238b0adc9019c46cdcaf986b282b14abfa0c1ed97cc7e24126692f98612828942cbe41e6e17cc7ffc13fe1dff0acf87dfd5d9215b5727c6b3e61aca0ac5358787fbbe9f3d4f9587c87cfba9f3e8395fbc832fbc9f31fff04ff877fc3efeb379059f6e3e619fe16ff741c663e63ffe159f0fcf8597d617188f9847d8201c70e9b0f98ee294afba1f30c010f0b82c5c1776167b0edd82a1c7739bf7986b2824cc3ffeb3790409829cc156e1eb70f278353c2d5e0c5f041f82ffc3bfecb790afc835943b8a17e904269615b96f30af705a687864a0cdb3798fffa7ce5faf20bc505078267c10bea3d8febcc7ffd5af216b704a7b47642bfdad798fee878cc3ffefa79065e82af410460c23051182cdc3e6e) (ReplayFast.packedGroup 6 0x60eece6aea6952249ecd585b6bd354156e17ed66127d3561acad3950adaa5a95e44a08150b26bc8e309ab1dd1546a7e35618021f890520820a42caece24d46ac30043f120d650fffb76541516168b0f458339413ca0be5040a8c364c7ce0b3b0b9d87cec1176084b05258792c2e960acb061585eac18360bdb0b558326c3f36095b049d8592c2eb61f2b74aa835042e620bc90be487e5c13ee178f05278353c3c328d5505b685fb4a8269124c6aaed55566f21f0edaaac56d4a8261dc50476833b4131e168f3e24831ed3b72995585c6997bbd2abec550adab5604a8260b6d592a878657caae1558499859cc3ce617370427af0637cab9e5533369399b3cab09335b2ab995418e60a730f27af0636cab090f048f85b7dbfd1e655c32a8303c2b1ea7c8c32ac7e241266aa556ff483074143a8f14d52ac7e2412660c2505129079b64ab1fff04ff877fc126e0b8f0acf8277c3efe1dc5752887e355cd1ec558fffabe5413fe1dff049b82e3c1a5e159f04ef87dfc167e16095fbc82db417da09ed0f1c87efc12fe1dc56f9285f0c17dedd657782916fc97060c7b047d8201cd9460a95332f9b3935f2b1e194bca8273c3c5e1f2f6bcae56943b9d9795cdca87d5c2dae16370b9b82adc2bae17ed3ec366e56107af3950f3e8213d650a1f3ef9cae8e55272ad3958bf6a4493272bc285051fb4493472b0c0f0ac78793c2e1e17ed3a497765610021fff6cca82a042e620c0f04878563c171e084f0f27ae6542e1e0b4d0bf6a8f63732b15b553e47665618021f890fffaaa541a8216b10f58856c4179217c904fb85e3c149e0d4f0f0ca3a142b6a4fbf05b685e2c11da0ced04c785a3d4d2a0b8d0ee2997bb4d2b083d4edc831ec2f4e0c670f738345c3b8a4f0ed54ac20f412661fff644a859f43cfa09230591859cc3ce617370f97876f43f7a09ff0f0ca8f942b6a4fbf05b685e2c3b8a0ced063fba254171a0d4d04df9d185ec22496179027a257202ac3e96102722563f1209330fffa4c54183a0a1d0b1b878bc2dbe1f7f0b7f87865a62a15b527df82db42f168f158aee82d9c3ece0bbb063d82b9c190e0d170ee28e72bf62b083d0476833b43cfe17bf176794c3c2efa17930401834b3a62b9d25069f64c561aca1fff490aa4054118a1de57a8a82b3c1a5e16af74d28773c3c328514fa8ae44543c32b9150fab82adcc5ca15d7428ac5e2c2fdac1a8dc8af4455224a96a505b6a81143f120933497c9befdf791d1158adaaa693222b1fff0eff824dc2b3e09df5764856d41aca1fff5fbc82db4103a0bed04f687efc12fe1ec5056282fbc2f8660f76cd2b7595d672f365063d823ed642a16bf332fbfb23642b178d24b0b2413242b1fff05c69399d87ca08c5440abd0543bfe159f04efabb24129a85a50b5f7d0563c320b4d06a6ba0552d4a0b6d5022ae0542cbef844dc0ac5e2dd3f21dbf66b47a0562c7ef61124b0bbe13102b1fff0697ba694169a1dcec80afff95dfca16f7056787cbdb3c9ffe5840087c043eae17376cf27bf97efca090f048f85f7db3c9f7e5eb72a5f94109e96e4cbf2c24cc3ffec3e558d2879cc13fe1e190bc5a8f943b8a0ced063fb0fa4137e0c4d3a30bd84492c2e604d1f2f4c943e7dc3e5d572a5b953bca0919052bb16933bcb1f89049987ffdb3ca0c25051282b3c3c3e091f0acf8597d634a1e190bc582db49fa9d9e58fffb27943bfe09377c72727963c3291e50b4a8273c147edae4c8f2ffb942d5e083f58d282db4df7dfee58feea3b94137a178b5b7482db42fda436cc772e56954d22d3c54fc275b9616dab1a4cb72c20043ffe0a810b408303c171e1e4f6d72ec6942f160b6d5b746ab9610021fff05c69399d05ca0a810f7b8303c171e0b4d6db260b9779ca091962d26f3963ffee4e505678787c123e159f0b2fac694169a0b6d7c2282c7bc9cbc4e50f0cb239389cb1fff0effbe3961a5e1edf04efabb25634a15b54cd27239610021fdd05a6835354d22976558d285a543d2a09950aca820fc3c7a173d0f2f831d42f160c1b0ee28212c63e25ec4cbb2c2db58eca083f4fc271d97408acbd90edf8771593f1db65840085a04121e1e4f53e472d962ddad118c5b2df07c1001f365866385b1c3d8e0bbb063d859ec3b760c87067d89f341661dd65849987ffc3dd20c950f0a82c55b14ac5650b1b8563c3d3e0adf4e92715963ffebf7905b6b2594178a1f570607b56942b3dc9658fffac595734a0b8ed8b2c7ffdc2cab9a504cf785963ffeb9a5049b87b7d974af0650fffbace4ec3e41c30bbb9eefc1a867abf4f2c831ec130e0a470ecba699415ce0bbb0f839805b34cb083d0499a6ce43e0e088705dd87eec3b76164706a385fe550ca8c650fcc859642b72177d047c8258c108661f4c632c7e24107a09330f82822141952d63905c987e4c185215730bbe82da412c60c8ad432c20f43fb27fa920df7c196c1ee0c7b05238225c3f12083d0fff827b42f860bed3d5f82f642d721f07044382eec3f761efb0ba382b9c2df60d470ef3a389412de177d0fcca18943f260ca90b4272e961aca1fff05f28c365324a1f3b04f6ad9443c96097f0b2588ac5be4a177705f79070c76ea60f6c6d2c5dedf4b2265cdad2c5b8de471d5a58f0faf6132b4b15b57b42796963dea0a4d7012716962b9ed0e8c2d2fd84492c2fc84dcd2face44681d9a5b70f98093334b0b6d5fbc7a6962b6ad580d4d2c20f42fdab1250abeafde3634b1fff4952856d5554adea50b9885e3c9f7e590f0adb77a96100217890fffa5a943e6208b105c79487c9f7e85a0cb52c7ffda1d29aa504ff877fc2b3e09df0fbfabb23354bcc252c879799b554b08010fff87c043f2e0937055bb0093254b1fff4e528295c2dae1637049b85cddb94bf6850aeb672963c721fff6a5287bdc121e158f63c282e3ba94b083d049987ffda1d291257452855f410e6d8a58639bda143bfde8a5860087ffcf77ea2257052835042f1e0a4f7b42782963ffeff2504ef85f7d2f09ff25e992bbc953249df25859d9344c7335ef258fff877157ef2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b0ba587d2c185609ab060d8766c17b608cb0b5582eac19361f9b049d82cac3e76159b05a58c3646d6231b169c682db43dda1ded6d0cabf04131ee6750b4774e37071a0b8d0b26856dc3c328d8cc1c6e06342b6e1e1946c6997bcd2de098f48b88323b1b1b0d655cc682b143feeff0d3681831ec2d8e08974094b76a3731b08010bc4ac624199a098f267785f74123ac18d0b47833b4ba5a451f2aaa70636b2f29db8c0c6c3594c5ce95250ffb82b15f441ee8d8fc4824cdb61a0c1d050e858742c6e158f0f1782b7c2dbe08ff057fa7f55a62a1f4305a18330c7cf20d5b05ad85d6c11b6178b0ee28212c14961e4b0ba587d2c185609ab060d8766c119616ab05d587e6c16560b4b0fc68dac46362f70d504682d9c2ece1f6705dd87eec18f61fa7057382e9df62ada1925c1877bb411b15dd0f0cad04416edff0d841e82d9c3ece0bbb063d82b9c1a2e485f3da97dc361aca0b6d0f76877b5b432afc10f3f85efde4a21765563a76c361002cb0d0f408273dd7a9cb0d8feea0c342d7a0a5f061fa5694117e1e396186c7715d4a1830d840085e255c1a0c810ff08204418221f570b6b82cdc1a029fd56e52835942b6a0b431f3c8330c16b6178b0525877141756096b064dad384172e1e1966b487bb58c920c374f068338c4a5a3a710abc678363cc60a3504c66b8363fba1e335f7a832f410460c230b1187e3c2f3e0bdf051e834f5741b1609550685cfc2fdad3d8d506c56d42f16e3f50f0c87e343c721dc55b74b292416da1eed0ef69018c2afe087f06a1bc0346d62c40d05f182f6cfd6a084b0ed5879acc345c40d86b28339417ca0815397a8c66c1856084b139283554c3cdf00d86b287e2c1896164b05a58212c14961e4b0ba5830ac17b60bab04b582cac11b6364530d18c6c419ca54e504bca2d9416b216b90f42827c43e0e0887054482eec3f761db10b238351c2ff2218b46c078fd61aca1f770b2685fa413c21dc565248ade4f4ee0d431b2282f95f3ea2341497090b6564a2157f043f9345563e9f9f5e0b0a5824bf261eed0ef68212c2afe087f0fc5ac7d61aca7a771b2282f94e67ead250b158b3444441bef58fc4824cdb9ea0c2505128303c3c3e091f4fea8350d79ea3e7906ad85d6c11b61dc50bc58212c3c96174b061582cac169631b11b58acb543c3241e705b682a55d43245bf04776f3d7ab4a0b1eee7af2ed42b6a9bb5040087f753aea16950f4a826543b2a1e3d709a8350c2f161dc5647ab83d413c20a770f0c9cc1391eb0b6d0fda823b50cf208df6b64997bbc1eb0d656dba829dc6dce17e9053a8286c2c360a4b0f2582e6c17960c3163ba8de143ddad6c93077a19e38eeb67450baf877b485b2b9c8edbaedba43dda1ded046f85d7c2f121f8d053a8306c1436084b0525824ac2f36770505cd988b4be099d7586b2a7f541a863e79066187d0c16860d5b05ad85d6c11b6084b05258792c2e961f4b0ae5830ac13560c1b0ecd8232c2d560bab0fcd82cac169631b11b58a69d42f1686750b3badba416da1eed0ef6ba8655f820cdf0fafb99d7e4a21765633ac7e3558e98675dca285934d1ce88f105af669d62f16ec7558c4ac9d5776a1dc55bda6c9d61002178904c487a242b8abbb557daadba43dda1ded237282efbd8eb08c575286b1d6100217894c3a888ed40ea0c710fd887b6413021f49069a829d42b4215cd1242661d610020d090f788e9e413021d9906aa85f0414ea16ad33a2681d610021789111d831c43f6209810fa485d445eb1afb58ebb87bb5ad9299556cec6ded616da1fb50676823b5b3b2b6e95674997bc3aedbbb58b269859cacdd9bb5840085a04121ea7c8e5dafced4121e8784f9daf4ed42d2ad784e9daf44d41a86f6850f2fa3f6416da1dc50f1cab6d44682402304036b6d61acad9b5054582f94102a30d95ad287bb43bda093f0f1fad9449a26d990ecdac35943c6609330bc587bb43bda093f0f1fa54d5526a16ef04f8b74d43d4a0a15495a87b946362092b069582cac3e56084b05258792c2e961f6b0b7582dac1176891928b7b24643bf21f8506a987acc3ae61e6504379358c2ae592b5840087f743c661ff90f3c879942ccaf735605a8c66d866ac1c90615828ac2c560b5306a98212c14961e4b28b7876ac167628a50b6582aec17960cfd047e87acc542a773705e88f58414020c90e05ac8ac414c20c4b04a58292c1a960bab0b7585dac542a20a4fb9ac7e243c6609330f3bb7c94be2a0c7b04038225c132e0c290ab9875cc173a3db90f5985c8dcc320b8d71ec8298ca02e16bae19acc66c8dc60c2b4b64877e3ba6b21eb4e9ac331c2d8e1ec705dd831ec2cf60ae706439bea32a6b0d650562aa4d42dddc535a5c18a00c18f6080704c38291c2b7265c2d49ac7e241266497905ec821959741d135cfeabda143cbde1358f2f835942f16a23505b687bb43bda08df0bafb68d42c9a17e904f09887c6f0a0a1b0b0d8292c3c960b9b05e599d141861da35853b87865146a0d5f06268bb73146b0d6506a6983b4118a0ac57c62833bb446b82355b74829db046b1dd10b26835942fd209e10b3a8306c1436161b1e818212c14961e4b049582cec17360bcb0fed8c36410620c310ff185e243c66a3d9435487c4c14c60d510ee294f143e92b9c90fb9878a485b2cb38cfeafe35509aac7d50b9887e5c13ee15b706b285fa4a23e084d791c71f563ffeabd504e7878bc1a5e1f2f75eafa695af29abd5841e87ffd5baa167d0f3e85cdc109e09ff047bbf75573c21f3efeeac56d5cb4a525704df85fb4ef3dadd58fffb9754126e0b8f4aea85ddbabab15b55fbc65756109a6006f2eae27542c6e158f0b6f85bfc16eec9d505b6b30942b6ad314e4eaee785d07189d5840085e25f5aa1f31045883524181e090f0f27826dc2f16ced505b685fb5ce8a170ee76afdb557ef2170efb6ac56d42c9ac6793705833b571520a8f0f8a9e55bf5abecd53c8fa73542b6a178b456aae78415ed8ad5e612b4b5565abb9e1063b74b56b21e16770476833b43aeea3d905c68771559d2) (ReplayFast.packedGroup 6 0x1edf5ff660c77bfda0d64fe8ec3595e23a891d468e820fc14ee15f97746634761aca083d7c8e855f410260bff057b857e573c2d4f8fc8ec3595dd1a15f90b3b831dd7c3abf790f3b624762d6ec41cf88ec30043f121dd10f0cb78743c820a110b0887adde489be1d8adab4863bc3b1e39470e8247c187e0a3f4fc263877abaaa61d0f0f87f7c107e801d0bd7698763f120933497c82715343a0813620e668761acaee8d0f7c85f943fca15e5490ea6784117d921de90c821bcb8fedb48e10ec20041aca1fff064082f843f2e0a570fab85b5c2c6e09370b9b82adddd1a1ef96aeaa2ca3883b0d650fffaffb42d2a1ed706878573c3c3e0adf0f6f8777c107eae0d0afc85ebc14ee1e19400ec2714b8fecd68dff6c2715dfd9dfed84fc8330d3fa9efed86b287ffd40da1ef904fc857e42bcaebed0f2b857dc3d9e092f0597832bc135eb66d05db7afb6107a09330fffb83b43cfa1fc30f118248c164616730f39822dc149e09ff047b875bcd2521e19063d821ec190e541706a1afbb43e7e0b4d1ab68cfd42ef61f7b05dd87eec2ff608470ec3b87b4122a1715047c85ce410f1e1edfd768d47415f20ca51a4089a437ddb1f890ada9da8c11da178b0ebfbebb5a9da82ed05dd8d5b417ba351d0bfd85d74dcf1faed8fc4828542cca7f43547682eec2ef61587539c821e4185217390ffd8b2f43f760c46c176c7e25a9da0bbb0bfd8211c15f208f9051887b442e726e797548753b61802177b0ac38331c152ad8ed063cb3ce43e71d8ed8600821642f725928d476c7e242ff6084706148b2f4132217397548783b63ffebf6d0fbf82ddc3c32a9f8dfb6c7ffd30da976d0eff834dc2f1e159f04efb93e42b6a99e0cbb6c30043f12916d06a085ac43d6209b10ee482f241a9e0bf70adb87865189a15b50bc5b25b4131eed6d3b51833b42d1e7c49063dbda853b71ed6d86a187b8c7cf2952532f78356c2eb608db0ffbb063410961e4b0ba585a3c18560b2b05a5833b5b431c96d84769504c1a863e794790bd13322db0c010fc4ab9b43c820a110b0887adc2f2e1e190bc59f7235cdbd66d048f828fc2ceeb66d8bc5b35a3acdb1f890499a91b42b6a178b753683094144a165f55ec831dbd4dbca6d057bb486394db083d0499878659ad20bbd0ed985dbc6bba56670f0b8245c1a2ed0f905dd87eec18f61dbb040b8761c2fce08fb3ad3a3ce4c1c5a46ddfbc832fc163e1e770f0c85e2d9e91986d8fff87cdc189e179f05ef82ffc3dfe1f772407a67842e7da06d8fee878cc3ffef9ad4bd6adeb43f86082306118588c3e6e0c4f73566deb73faa0d4373d665eb619fea54cf3d6c30043f121fff59d6835042d621eb104d8877241792178f05278353df599b3ad8fffa8eb413fe178b5cd668eb612661fff5cd685e2c3b16098b0eff834dc2b3e09df0ab985c5c112e0c9705dd831ec2cf61f070f739aff3f35b08af68746e6b618021f890fffbc2b4171adead06a085ac43d6209b10ee482f242f92178f06278293c1a9ec6ccef56c7f743c661fff7c56a9535b55a082306118588c3e6ee6ad8bcf82f7c17fe0a3d069eae8343dfddaad860087e243ffe9fd506a1b8ab43c821fc9069b87add47b1e2ad8fffb12b43bfe159f04efac3347cf2087506ad85d6c11b6084b0f2585d2c18560b2b05a58c6c59999c4adf74687e350299f8ad841e824cc3cfa1673045b87e343e7e084d69927c2b61aca083d049987ffd485a167d0f3e87f0c12460b230b39879cc116e0a4f04ffb85553faa0d435d9685fa463620b2b0f2585d6c7cf2a3e4dd96ec3e43e7e3e790fa182d0c19860d5b05ad85d6c3eb608db04258292c3c960d4b0ba587d2c185609ab060d8766c17b608cb0b5582eac19361f9b049d82cac2b360b4b1b58aa8b5d25ab411047b7a4b61aca1e1906a6826fd22e21d7f671682b143fde15d305198785c1a2e0bbb063d85fec108e16c732e1738b71a120c7f0429858cc3c2e091705dd87eec2c8e0d476d16bf7e43fddda2d8f4285fe447161d6ed516ee51411ee1e193f54858cc14669c2d58c4875fc2ba61fef6d0c833b410a60c7ece16c35942eca16c5056287fbc10a615d3063f8a89558ea1d7ed216c20f412661fff52a6b7b342afa0913068982c4c2e260a730f5b8353c17fe0bbd0eff8d77578329fd50f0b8245c162e0d4305dd87eec2cf61dbb0bfd85d1c3f4e1dc705d382a1c4682a1cd6ca682bddabaa0c010fc4832fc7cf20b4306ad82d6c2eb61f5b046d8212c14961e4b06a585d2c18560c1b05ed8326c3f36093b05958566c169650032b3387ae46d621dbf2fb3a45c42efecaf94684859fc1a5a1f2d04ce82b7418420c292e0f825b3439b31b105958792c2eb63e7940a677b3618021f890fffaeb341a8216b10f58826c43b920bc90bc78313d8d9b9fd506a1beb37489a8c4cdd66c7ffda19a1eff069b8567c13be9fd506a1ac3347cf20d5b0bad8236c10961e4b0ba5830ac16560b4b18d88dac5999b1fff7466ac62412fef8cd05f7b686419da1fbf6c6697a3bf19b15d30519b63363c2e77e7058b7a3361aca1fff056282fbcf57e4c72d866c7ffd9899d0cd860087e25dd1a1e410508858443f921f374ca2bf114100215b51f3c82d0c1ab60b5b0bad87d6c11b6aa4d51ec8212c14961e4b06a585d2dbe52dc4506158306c3b360bdb064d87e6c12760b2b0f9d8566c16961f130beb8c3646d62917106668214c106e0ced052a829d4f03e082cd2a6c7ffc3c6e1d8f0fbf85bfddd19d94d8fffbc53413ae0b0f04ef828fd0619f14d8fffbf9343d6e0d4f05ff877fd6822814dd4d2832fbfc9b0c010fc487ffdb89a15b56526a7f545af20d430661ae9342d621eb104d8877241792a44d0bc76e9363ffeaa4d069b8567d33c1aa4df054a0c33949b1fdd0f1987ffc10460c230b1187cdc189e179f051e834f5541a1efeee26c7ffd189afc455706b31377ef20b3ec626efde43e1df44d8b478862c10a60d473c7a858cb489b0d650ada87d0c16860cc31f3c8356c16b6175b0fad8236c2f161dc504258292c3c96))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb6d57ee8295c3cae15f70f678573c125e0b2f045787abc135ef9ad0afc857942e9e0bb70f0cbbf74169a09c518dc9eef4190e0991063d8cdd3dfbbdb6966126bf7618021f8906b287ffdb3ba0a4105f0820a43dae0d370f9b822dc2d6e99450bf68775d063a1f4305a18f9e41ab60b5b0bad8236c3dda1ded04258292c3c96174b051b820dc3e960c2b04d58306c3b3608cb0b5582eac3f360b2b05a5a3c846362cf1ceceec30043f121fff4d6e835042d621eb104d882f242f921f97068785e3c189e0a4f04a78353c2fda0d650f8787bb43bda098f0b47b1b753faa4fbf0afc856db8dbb0d6506a1a91347cf215e5479066b761aca1fff526e858dc15be16df0fbf823fc19fe0aff0b7fa95342bf215e50f3782ddc3c3209c5726e834fcf2c6178b0ef6925e59822f940f26ec2d352f39a4dd86b287ffd3eba16950b6b8277c17be17df061f828fddd1a15f90af2859dc2fda095f3cb18f9e43dda1ded066fa3c843ebd9f5d86b287f743ffef49d5dae85af410260a5f0affbba343df209f9442e85fb4117dbb5d8fffa71743dfe1dff049b8567c3dbe1fff0f1cb7174167e09c506b287ffc13da17c305f68207412fe1fbf752e85ddc2bf217e94feaad6950aba0c950f0a82c558ac9855dc592879e43f120d65049987ffcbe2a0c7b04038261c2d8e0897472e82b1417de49790432856e4152a1f250452830a42ae616d32b9f63977fd9209330fff87a9410ca1e6505f7855cc13e2ea39605ab0cd4f57e8e80f52eecb843ffe5f15063d823ec100e16c7044b9809412de641738a187994a67e0a94ee2ec56d586199c5d86b2a51743c3e083f7746857e42f5eac9d053b651761acad05d0fab82adddd1a1ef904fc857e412ae0b970f0cbc17510bb15b552087c1762bae30096bce741763f120d650499a6e74184a0a250bcf8597ddd1a15f905d7831dc3c32a79d058f82d35af3b09c54bcee3695767233f4d3cec56d4eece0d430bc5877153a6a0a94cdcef86742b6a178b0f76877b41aca1fdd0f19878e43b8acd9d04118308c2c460bff051e834f594921ef95d06736770b3aea5106b285dfc2cfe8f211f3ca7f542bf25e66c2cec3594107a09330af287795dd1a9fd504898344c2e26177f0b3f8f914ad2de19dc0cebba342fda0cbec0cec35942bf217ed6e4e77a766e5a5a0f3e8983004107aea9d2f218216418b288f92cea85d042efa0c7b0b5a82f1c2c4e08350bba7aa761802083d2f21a23e418f60c8704138589c19721fd90bec85df42e8215d519d677276197e086f0f3bab2763c3209c52e3f9d44be93b083d049987ffc3f861e23049182c8c3ce617370eef85ffc13fed71d047b878643ade6929063d821edbe3a1f3f05a68cfd43ef61fbb0ec38fbd3be3b15b527b38350c3b8afb1ce78ef68646d6217650b62b19d3ae3bb9e10bf687cfbce3bc21d6d8e8777c2ffebfecfd8eda4a418f65416ed8eeac7415be0aff5ff66ac77e63a15cf0f57affb3e63b931d06878253d7fd9931d8fffbf4742bfe) (ReplayFast.packedGroup 3 0x913d06a187d0c7cf21dc506ad8236c1096174b0ae5830ac18361d9b052d828ec1696ab3d0f0c88d0410ee0807216ca4b846d620c7b044f82a7dd47ad5d0d59ef94f56dd20b6d0f76877b4153e089f1b5887e3410029d35629a87dbc13e2223b0638826041a6a0a752f8a8295418f67b630b8f794f610020d65043b859347e42dc3d0bf4959bcf01e0c310b6287a4d84a21ded15828227b227b1dc5561e821dc2c9a746f06b2b28f446820807216c831ec113e1ee706768910525c20a9f14828306c3c36084b06a587e2c3c56733f751ec2b1497061f6ee51ec3595b87a55fb0f76877b4520a0c1b0bf48212c3f164dcb05629eeabb87b0b6d6534823b5d0a1ac3ddb7482db49f7d8c3d86b287ffdce3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e1965b27faf61002178906b287ffd457a16810b9882d2410ae1ef706078243c2b1e0b8f04278793ddd1a1ef904fc857e43bee09b7442e878642e1ebf7905a6857b42ddade9cd15ec5e241aca1e330fffa30f4178a1757046b8283c2d9e0a1f0b0f87a7c133e1d9f05cf8217c18be0a490b99a56941a3e178b785e857e43b5efc01043b7c2f61aca) (ReplayFast.packedGroup 1 0x20041aca1fff7f5e87a041232165704fb8333c159e09cf0f17834bc3e5e16af74d28773ddd1a15f90edbafde5102a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b68 : f 68 = false) (b84 : f 84 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 44, 79, 90, 113, 120, 136, 169, 175, 176, 181, 193, 206, 249] := by
    by_contra hno
    have : (neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 136 ||| 2 ^ 169 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h44, h79, h90, h113, h120, h136, h169, h175, h176, h181, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b12 b22 b39 b45 b56 b60 b68 b84 b87 b88 b90 b96 b103 b124


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e0fee83f701f761bdc0bdd01ee0eeee0ddc05dd0cee04eec03b83dba0edc06dde1adc1cdd066e026ec11b801ba0f5c075dc36b806ba1d5c0d5d81570257402bbc3cb81cba0a5c025d87170317408b810bb801707e740f38373b05ce01ce876701677826707a740d38353b054e014e872703277024e004e87c703c76031c1d1d028ef8047078741c380c3b050e060e81fb077b706f602f6867b027b60eec06ed0d760576f01760e76833b023b600ec1f6d03b60db6e0b6c1d6d06b602b6c32d812da1e6de066c0a6d0e360636c08d810da006c1badc1ff80ffa1bfc0bfd80ff077f41bfb817f067f413f803fb0f7e077e81bf06bf7057e01d6876b036b605ac19ad04d6fc03583d5a0eac06ad86ab02ab43958095b822b07cb41e580e5b0d960596874b034b7814b024b43c581c5b03160d16828b008b7017e0e7e830b010b6082c002d0fe6f07e603e686f302f3603cc1dcd06e602e6e19cc09cd00e60f66c19f80d9a1acc0acde02cc1ccd06660266c1198019a1f4c0f4dc0e98369a0b4c1d4d815302534029be1e4c0e4d03260d26c1498389a0c4c044dc00983f1a0f8c078d86e302e3409f811fbc3b181b1a058c198d8263003f43d181d1b81a306a340518391b06460fbe812378223002343e181efb0786038686c302c3701860e86834301df6090c010d0f06e0e0c060d0d060506c0418381a0c0c040dc1018001a1ff40ff581fd06df437ebf82fd00fd43be81beb02fa0cfa827d02df70f7a037a86bd02bd60cf404f5047a007af07ba03ba86dd02dd603741d7506ba02bae1974097500ba0f3ac14e804ea1c75e0c740475043a003ac3f681f6a07b41bb5c1768076a037c1db5875f036d40b68336bc1368036a1eb40eb581ad06ad41568056b872d032d40968116b005a0f9a835f7c0af81e6a197c0735825f06cd41668066b814d024d402683c6b00be0f3e839f028d7808d070d41868086b041a001a87f503f5703ea01ea87750375605d419d504eaf00ea0f6a87350135608d400d507aa033ee0b541d5506aa02aac12a802aa1e55c34a814aa02541a7d83150115400a83f2b86e502e5407283b2b06ca02ca86657e0e9406950d4a0e4ac1e280e2a09140c15c1fc80fca0be403e583790679435c805cbc19c809ca1f640f6582d900d943ac80acb86590259402c83ccb073203328699782990099438c818cb02320432801907e9707d203d286e902e9603a405a504d2e01a41ea50d520552c0548194a00a41f25c0e48364a03241d25834901494124be0e2406250d12053ec1448044a0c24027dc38f8378a0bc403c587710371403883d8bc1d880d8a1ac40ac580b1073143e880e8b86d102d143a881a8b02a204a2805178791031140888108b00220fc283e101e170dc205c280e1076160d84198500c2e0c7c047d05420e42c1908090a08840085c3e081e0a07041b0582c100c143a0bfc1a080a0a090401058381018143408140b8081070141808080b040207fc81fe06fe782fe00fe43bf01bf302fc0cfc827e07be7037c057c80be021f61cf80cf9027cf047c07bc81de06de60b78037904bc00bce0e781a79053c013cc38f008f200781fb9e0fb803b900dc0f5cc1d700d721ab80ab9c0570397208b8007d83ce07ef40e73e0b3803390e9c069cc3c7014720c380439c107000721fd80fd986f600f641bb01f7bc0bb033b209d81ed983b601b6435b015b380b60136411b001b30fac07ac81d6786d602d640ab002b30f2c072c819606967052c012c81ef071661bbc0459042ce0bbc1f9907cc01dec3b301b3219980999c03303d320e980a998726032641133f038c0d8c80c6074660d181dbd06de028ce091801190f0c0d0cc0430183205bc0819e00181fe903f40df4c17d007d21de805e9c33d013d201e81ee983ba01ba435d3c15d005d21ce80ce9813a023a401d0337b83da01da436d016d302b40cb4825a707340d34829a009a61c680c6902340434e00681fa907d403d4c375017521da9f06d402d4826f006a61ea806a90d540554e02a808a907940d94c165006520d280529e09281e2900de0714c145004521c280c29c00503f9207c81bc982f200f243b93c1b900b9219c806c986b202b2405903993833201324119001930fa407a481d2705a401a487520152609480e4905240124e1c48044904240024c3f101f120789fc371007120988018987a203a240d10351382a200a243d7801130f84058483af00c2781af06af41a10157b06040404800207fc70df802f8827c007c61ef002bd0778f00780fb881dc06dc60b7003710eb806b8e0570197104b800b8c3ce014e202701c71e0c70047104380038c3f600f620bb003b1c3b601b6205b019b1826c01ac41563e1cb00cb102580458c1e6012620e300631c3460146202301c3182f400f443ba01ba3c13a003a21ed01cbd83b401b44197835a382b4012f439a009a300680fa883d4781d4022f416a006a302a8012887140314702280428801407e460f901b9101c8e199001910f480748c0d2035220a900291c01201e2207101b1182c400c441c23f03080d088284002f61f3c0211079e0f70e073c1b3d059e019ec0dc03a7a0d3c00e1e053c093d009e0f1ec16c01c7a0e601a61c14c004c20c600461801807e841f43c0f40174203a01da183680168433400c7b806807a840d403543055001508228700500f9083c801c861b200b210e900690e092001210f100710c0c4034421a3df061002108208028f600201fc107e003e0e1bc003c10ee006e0c0478387a1ac008c1e0f4007410da005a0c06803a821e400e41c3480148202401c418310021040083c3f001f020c3c0d818260010f43d001d0381a002a040500390306400240822070040078081c002c0603000d0102800480e01001e0103000d00c107808020801ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb020d822ac1356086b05c38389c1d0e0a270b9244c563d8a0e808e8ac3eec10f60c7b0455826ac17560b87071383a1c084e17248c0ac240c083910158215878123fcb0bcf07de8280419da0869063482f3c1e32094d06cd83e6c10b608ab04d582eac1c4e0e870cb88109c3d4913658476823741dd11565871983ccc15660933045983acc1596042b06a5878143f111065847683ecc2d8a0933067e848a23b4b186905f2456961c66093304d9446961a920d888f52c74e416d916a5879583aac29d208ab04d58371c1a4e1d390cb845c9619da094d07b682db43a721925865e826f41b391e258491836722c4b0e35076b468961d8a093b079d822ac1756139907b5828c22f8b0d91074046f16173a0cdd020e477163a8a15c5847683cf4167a041c8f62c3a441a1116c587d9831cc12660eb305e58372c350910c58500833b410d20c69048c44d161f220ed08ea2c112c1c960d4b0499822cc1d660fb3073982acc3721144585968611618da096c8822c2d8c1e560eab0455826ac1e4e0d270e744661621f2197088c2c3e441a111e85851a824d413ad1a858f028250a250b09ab069347216111e0eb105f884c142ea20dea8b82c2d34129a0b8e8982c280419da08690734838e2220b0d25074047816160a0d63076986142240b086f07fc83de413d209690762824642d620b3a89fcc2cb41eda0d6d05c6831b223f30965074047be61aa20d888b7cc2a0c16b11af987a9831b225f30f790437473e612d20d988a7cc48841a2a10f984d5821ea3ef3093b079d822ec11560bab04358286c1ed60d870ae0459e61b5a0b128d3cc10243eb2123907388362414360b1b0455821ac12760dc70593858042d720b4d0fcc45ae615e21ab9885c83b1438320eb905118298a21730b63067c810e4162609a30531474e616c6096307318264c3c730d530589458e61b120d510218448e6207208ab04f582d341be1103982048286c15360e2706c485804080a0d5105b1810c414520f6b07d682eac16260f3b067c83b123eb30b630758823e420b20a3104b5835ac1ed608ab055582eac1c4e0f1b079d858042d3110598688821ba3f330bf10ba4848823733086b072344e661402040907958286c23330f410508836222d330ec506648281439330b2d0589452663f5209428c4cc3fc4160a0d2904948342236330fb90fd844c661c5a0d888e8cc24cc1be51519864c844a422330bbd06ce47866175609868b0cc24441e811a19875e8367224330bad06c44706608120b630202828143fd30d89058982c6c10d60b268ef4c10ec147608ab05558286c1c4e0d3b0bb0862a239d30f930589453a61e560eab0455826ac190e0d270bd044da617ea17a9077d874842ec1116987ff82f9c156a0f168d34c34d419fa0e150c248250a30d30bf305998382a3f530933056545ea632e20bf504d5837ea3b530d89076284dc4143511a9874a825523d530d630649842a235530d8907a08246c295309ab0755462a62c020ec48854c104414911f29872982b8a2e530ae30759828aa26530b1106c4474a61ed211288a94c3d041b420d588894c33b419320bdd048c468a61e6a1c288914c112c08391c298e088724437220fb30639824cc1d66044b05e58372c25a119c9820e824cc08951ec985b183a0c2ba11ac987b5854241756092d0c64c261c1ed910c984d58246c1b11174984d582faa36930b63050d82c6c1156086b049d8321c164e0ec507b682db4125a12f08c24c272c11660ff28fc4c107419fa09428dc4c74841b11138987cf83c4410dd1589820482d8c12360b3b07438349c32e20d8905b6810a41f5a0ec505c982c4a36130d110588829ba3a131bf107624542608120b6304b583dac11560bab050d8389c130e0d89058983eb416d917f184d582daa37e30905058944fc614020ced06e283f141f3e0d2d0b78c3db43ba20d548978c234c16251cf1820482d8c1f5a0429058983b141c4e13718455824ea3ae309ab0743455c61f5a0b128cb8c3a1c1a4e160107b6459c619da044707e38367428e30a6304ee8258a20e30a330d5847ec614020ced04348259c156e0ecf049784884123216b184d583e6a35630a01067683db4190e0a870743822ac155609ab05c3827ec1f8e09630531827741b3a0dc5021283bd23863040107f882c141d020d090650824a41da113d18492811523ba31f5104bd457461d260ffc8ce8c2aac13f511d1878982c4a3da30ced042e8297412c512d18f5086d4239a304010d0083fc231a304010430842823ea30aab054345d4615560a3a8da8c23b41ac61e51053e841442b420ae28f28c2c1411da0d6305218390c18fa185184e982b8a20a308ed06b1829f429c11b91820083fc4160a1e1107408264410c20ed10930834a41a111c918582823b41ac60e33079982acc126608b3075982b2c08560d4b0f70478461fe20c610c30849841a111c118582823b41ac60a730739825cc126608b3075982b2c1c960a2b0f70c7a8415c609d30ad08390c29c30d03020e463861fe20fff068f834222ec30409045483aa41b111d61850d8246c115609ab06e38111c374209628930c2c1412520b91076846186160a0d2906f0827422f43160105b646e8619da0dbd055e836722b430b0504e9823f412851ea1858283b4c1e060e428950c37c417e20b710c50c2ec41e8110a1863083a023e43040106b2810341a420a148e90c22ac14351521820e83a041a960eb30559458861a920f6c8d10c3af41131122186938580437811421850083aac17d60f4106b8837c237830b6b048d83a1c2b830a3102188102416da0f6d07e483d241b111cc1845583caa29830db107a04630608120d9b042d822ac17560a1b07f5836241ce20df088a0c280419da0eab07cd83f6c1c760447048c8326417ba0d9d062e82ce412720db105ec83fa41e811e8186c4839441e811a81820482d8c1236089b059d8349c2c020ec50702824141b120b13068883ac4165a0cc88b00c480416c51a018a0083a0224030bd3021982c4a28030f330459839cc1a11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf088b5c21c41be11e6b848182c0c24d51a6b87648342224d719ab0571471ae11da0e150de28285220d7041d070182b8a2f570903072146eae19da0b6304be82df41eb119ab847682f2c08560933045982b2c1c961f888a55c280419da0b63074183d0425ea0da10550825f41ab20a99077c82c4c1ea613cb04b6470ae08120ced074183eb41f921e6d054c861b22797042d04da4772e11b20b59075082d422397041d07018390a2d971e050d65c390c259708ed06b182c0c216918cb820486e2c1b120a1b058d822ac10d60c87059383db424960b6c8b25c3c2c151613ec8925c474c16c51c4b851682c4a28970ced0f4582d8a2097040906e386a2c37111b8b850083aac17d60df105f8829c431411e8b856183b0c14c51a8b820483f1c144e09ab043583a1c08360b6d05e4837c22617164305714742e37420c988a85c218c14c5190b820482d6c1eb608ab05558286c1bd60d3b06c48402e23aa0df08ff9c588417e117f38204835ac16d60aab04d583d6c17d60859072482fc235e70879067682d8c22e614b3056183b0c1e9e0a3305a686f0414c609ab07e3445ce08120ced044e832741a9e0a3305a686f0413560eab05f5837c417e21d750e91825ac1ed608ab05d58286c130e1cd506c4452ce08120b630b0984c4c25a60d8f042f828cc392612210dce87e64135609b105f583f1c26da0df10218827241b120a1b04558321c1eda0b6d08e9c28b419ea0b1306a98298a25a70a330e498488413560eab05f583e6c2ca60c8f073787e641be209b109b6875d22ca70a0109c982be421fa0431051886d5413320f410750824622727189306888748c14621f9906b58113c15560e2d0f064724e149a0b4d02274624e3626044f052684db42ed91b1385a68730a26270a010676831a4085e088f072687ec22c270a010676821d43c8617e306348223c3fc70b4d0fd845f8e08120b630e318323c1b1e0a3309b182c241a220a3104b583dac11560bab05838261c2d860ee309fc44d8e229a04090aaa83624143608ab04b584d3234c70b8d07d18323238c70a0102048648c0882086f051982d3424421f790dce826ac1d8a0aeb05f583f6c1c760df106e4869e412d20bd90678824e41446155c8e91c10241c9217ec8c91c102414660b4d091087de43f3209ab076283aac17d60df10eba8372412d60f6b045582eac143609870baa45b0e16c6169d0df8872f239870409091087e64346a09ab06c48555417d60a1b06f8822ac12d61d748f21c3d1434851643857e8250a34871c0305c684884373a10ed04d582fac19f604070f418460c1b1e0bb50b414460e25f211028f41c3de4119d1683850082d8c22060c8f077c82be4162615090751836b408621b55044682a841e811103820487e641be20949087e875d238070a010204875f4169a12210fbc86e743f3209ab04a482bac17d60fc706f8843f4086209c9055086ae419e110fd85b183dac2a120bab05c9863223afb0f790647455f61e560a1b0f40445f614020ced04b582dac115609ab079582e1c1f360899064c82da41ad20d9d020c83d02337b0eab07cd8226419320de90f8644af61ef20a6e8e5ec45341d8a1a25079d8254417561fec8d9ec2a641db608c70c36454f615560caa8c9ec3db43d2a0b6c8f1ec1024125a0f6d06438261c11560bab050d83dac08620a3106a884ca23bbb0a01067683a0c128a0bd30b008249c2d3a0aab0634829a4163a09db066385be236bb0ce5058a44d7613560f9b08624557608120b630589824141b5a0ec505b682be4190e15090455810c414361ef88dcec389c164e08ab0435825ac190e0b1b0ae045a761c4e0d270593822ac1356086b04b583aac163618f48d8ec321c130e08ab05d58286c1ed618f48f0ec3294085a09548d0ec27e422d9121d858182b8a383b0b6b08fa82c441461101d85b4836723fdb0f6b021845fb61a921c75051844fb61b6a0a0c8ef6c3de412d2102c8cf6c5eb41ad61ac90555834b416221e0c8e76c2d8c1c4e0aa70926443b630aa0bad0a7445db6378214a909a644db61ed6150905d5828b43191116d859683e4a3cdb0b63059d8349c2d1a0ec48e36c2c4c1a0a0ec48c36c23641ab20fdd054145eb6140204310518825442c3115ad8204833b416c60f7904b4840b41c0a090507fc836241436091b058d822ac1356086b06cd810ec1fb604470593844a417b20b1306ce82c8c1271102d867683b143bd2093b059d822ac13560bdb05c383e6c12321129064c827a41b3a0bd9062e824e23e9b0ced07cd8111c2a31134d8500810c436aa194d84a883d02229b0e0506a883b142baa04308926c334c16251c4d87bc826ac3501184d85b1827ac17d608ab04d582a6c1c4e0b3b051483b141f5a168d877c82c4a351b09ab0d3a44a361ef2096905cc45236159609428c46c349c393219708f86c35a41e81170d846483b12361b040905b183b14119209f9057c858323c1b0f1b06644583615320b130806825b41ea61b3506784403608120b630464827e42cf2096c8efac2ac41e8115f5875882fc233eb0d69048c447d608120b6b048d858e235eb0f79076244bd614020da105508336231eb0a010204810c41462095106a8846623aeb0a010218828c415420dc107a0459d6139a0a928d3ac3de412d211408e3ac3dac3c320f6c8c3ac28041be20bf1053885302376b0b130516825b23b6b040105658272c1b960933045983acc1c660a7307f9831cc3a6910b58571856843029173586f482262366b09e905ac44cd617d20d9c8e9ac3a0431a21899050a832841da11635874a83d52346b04090ac4826ac17d60df105e48372416da0ec509eac361c10d608ba8aeac3cec17560f6a88eac37241d891ed586768325429aa085d06ce4735617920b6c8a6ac33b41a2a0ddd064a47d5615560dea8baac46941ed91b558708828c226ab0f5b0eaac2aac17351555820483cac1d5608ab04d5825ac12360a3106888362230ab040905b183aac29d209ab06d68246c1a4e19710e4c836223d2b1ba10e9c45a5613d6) (ReplayFast.packedGroup 6 0x41b0fa3822ac155609ab05d5821ac160e0e27078d82aec16760e87063d8289c69020ec50c7f82ac441013481820482d8c119209f90f1c825b24103040905b1835241292096d0e738354c337e18969180c102419da0bf106f882ac41a9209b104a48417c1b3a0cbd1600822ac19760fbb06e3831943a9e0e629600c280416c60f2b050d82c1c384e0f4106d082e8423fe096d063683d4c1aa612ae88ffc2a1c1d0e0aab04d582aec10f60c65078a463fe14020ced05b18111416a60b130da78367433be043d065e8108c13260f150ba78332228ff0a230589461fe3b960a00883fc389c3ff608ab05b884efe13d60df08edfc2fa4344115bf84f5857d2337f0ced06d1841bc267e0d9c8d5fc2e1c088e0e470455826ac10d609eb048d83eac24cd133f87e18467c14c5153f870b83a34122d113f8ab2823b23c7f0a0107a087dec31dd123f85df83a3414fd143f87958495c1955103f843f83a34137d17df86eb83a3417ad13df86bb823dc1d1a0cf68cefc51c419d911df879583eac1156086b06cd8371c26dd14df85b183ac417e209eb06f5822ac15560bdb0713828ec17b20b130511834e234bf0a0106d58216c1e820419044c4417e19da0a1d0c8f85cbc1f860b2d08cf8575c14c5119f883787b441f26104507938229c194e08ab0555826ac14360ec706f585e5c28de0bf08c8fc102416c60ee30b1b82d4c1aa60ec5059d822ec1356086b05f58361c17e20d4904b6457be135619ef87cd8111c34dd1eef876285bbe12760b3b0977c22ac13560b870b37463be1e560fab0455821ac1b36136f872384b3a3adf0eb10be7455be1fe208730739853da3cdf126f06b1459be1f361a6f87e384b3a24df0f330b0d85c6a28df0df10e138218a20df0a0106e38289c1156086b079583b1c08360f4106f882dc41ae208628957c32f41cc6093d06e3822ac128d1f2f855082f422e5f0a0105b182c4c1c4e09270693822ac155609ab04f58271c1d5614210c5d837c4357608628be7c2fc4379f09eb07f58106c11560bab043582e1c10b60a270967c33b437421b5b073182264147a0d9c8ba7c2f0418c91b4f87e1826f412c51d4f821e83c522a9f105b04a14653e16c60b2d0df84793e1356164f85b58236c16760bd106cc839641d89104f87f88358c351e0e430565824cc14e60bcb069583424206e0ae28d47c79ac1ac5128f85de86862391f0b6307438349c2ae2096c8f87c2d8c13d60e0706438371c17e2096d0d078298a3c1f0a0106d083d62341f0993067a83cb2381f0b6309fb85cdc3eee0a6304c984d74316d13f7822286a5c081209c90e7b826ac17d60fc70a3382fc239ef0ddb06ac453de1a12189907c882b423eef04090b3b826ac17d60df106e482f241d8a13d504b6459de08120b3b074383b140852096c8c3bc102439e218b704d582fac37160df106e483b141a7608bb0555821ac120e0d870796825b2316f0b63059d8349c38d91737820483f1c144e09ab043582cec0836100a8f1bc37241be116378204862ec294e09ab05f88352439cd1037858282fe42aad17d785b182c4c1c4e125704934575e08120dc707e38289c115609ab043583cac14360b0707438106c17e20df106a48709c3089155784d68394a32af0a0106d0833c23caf0bad044682dd412d91257845582aac190e0f070c224415e32160b988fcbc2a441fa9179785f88665c1be1139786f887d6c111915978c3a8631a332f04090913850823d2f096907bc824e2352f0df107f582eac10b610c48c4bc2d8c1dc614448f8bc3de412d20e388d8bc33a41e81131785b18246c16760d270589810241ce20a0506c4825241d8914178cb387f9c2b4e0df08ff3c280408120da10538836241a9209490e73826ac1f3604470973c6e8411311ce785b182cec1d0e0d27076284bc412d91b6784b5845f411560b870dd04659e14021f7b073182af43a4e14c08933c2fc4384e0df08a33c10e414c518678500810241b120cf10558833ac2a7a0f408ad3c27ac083608ab043582e1c144e1ba107314729e1c920bd08a53c33b413d6041b0455821ac170e0a270b9d4749e19da0f2b07d5822ac10d60dc7072385cea244f0e71087d4709e1402040905b8853ea204f0a01020482d8c350e08b50aa383d0414e20b7106c4835241292096d07628531e11a60c6c8c63c3ac41b1110c788e882b8a3e8f041b0bc3821ac197a0a2707314551e08120b6305f8837c417620ab106c48372417920ec504b687e1e17260f2c8bc3c33b413d6041b0455821ac170e0a2706ce826f41cc51a87820485a5425751c87867683cac1f5608ab04358371c1c8e192507314741e156a12208a83c3f1c31760cbd07314781e081209050762825241b12097106a8821b414511ffb8500810241c4e0d270593822ac1356086b04f583aac16360bf106f8853ee1e820971087dc2ac41b111f7b85008371c084e0a27045582eac10d60f2b05c38216c08360f410e8583f0417e1187b820483cac1d5608ab04d5827ac123615bb85f8837c41362097106c445aee31b60b048d5dc2dc41e8112bb85f8865c41a9215888c5dc33b4088e0fc70b9dc36741cc60c5d0531474ee11560b868a9dc10b4194a0f6d064382a1c11560aab073d825ec2351183b867683e6c088e0fc70dad86e841b3a0ba307314676e15ba11db87918348c1f620a6305f88289c10d6041a8c6dc2ae41e0a08b88fadc2fec115609ea8dadc33b43a161ba106ae8258a32b71d7104b64456e1ffe0fcd04ba8229234b7042b05714496e080218990eda8270413a1105b8e358390a3f370e330799824cc11660acb080a8250a3337042b06a584b2a3d370ef907c945a6e1be60ff3090d824cc1166044b05e58272c2595171b87198546c1e65131b8732810723a370f2508fc4546e126608b30565810ac2fd5161b8459810ac2439121b86f983fcc126608b305e58272c2fd71e05072146fae08020cfd04928290c17ca0cd507908115419820e808975c10041ac60e6505f283b041d020921059083f5414a60adc8ab5c6f042e92))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25e9076283cac1f5609990455821ac1b360e470e854946608061a1c9c8cc102436ce201906c482be41a220bd104a88b064135608db059d8b5c41d892c19850083aac1f36044707a0835a43a15201986768286c123608ab04d58366c088e1ba10e858226416d213349af4c6e842e6925e985008102452520905076282be41b120d510e15828a417a22031074c854a279d3154707a04b3a6391e0d889a74c10041fe20b0507ff83c041102096106b082d841ec2090905d38299c11ce0ee7068b83c5c152e0b9718c482764170a0d6704d382ea46f5126698dd0897c274d30409078883f441aa20e9506c482be41a5a0cc907b683d541aaa09fd07ba821926f530a33043c86d9c5b52134d0218835442aa92da985008102416c61169055a832d4082e212905468477c55a216ef0cf7826ac1336095b06ed83dec1a0e0e8705638349c52520ee3048283b1415f20d8906a8870ac391e203105148db041e820da119b04a4a608123fc905b1484a608120b6314648e324140609031ee482994122e0b8d08ef8ab4433de09ab069383a9c57923fc98589879b41df20e0514388362257930dad048283a8c19a53dc984768a724083a13d10492876925393044b0525824cc16660df305058342c17ca0a5504ea83894139a08ad070b82934706138c997388110a51930f7d06c1833f415fa3549052682e341c2e09170712829941baa35f105f24d52611da0d630cf7826ac1a4e0ca71c248107414960e4b0599822cc1a16042b05ea82b8c115a045317e84e1261ac60b6314048399412160d0b049982ccc1be60fcb05f282b8c1c4a0453070b82c4c08460a2d0f4d4c6266c122e891f44c2d3410cd2e8986dc8219c4d130a331d44c477c55a21bcf126848a2619da319105de82d741929248984d585624161234f118d8482261f660c73049983acc08960bcb06e586b2a66130afd13a882b8a7a130fb30439831cc2d8a0933045983acc08960ff306e58416a6c130e2905d48269c15a20fb30639824cc1d66044b05e58372c2d95280988b48c02612060e6506ea4ffc67ea20bf097f8c745467c21bc093f8c38441e813bf1944882db257e30d23021683ec420e20da509b44d7c63a32090a92f8c398c7de2096294f8c398c75e2096290f8c26c46a213ef1867682d8c1d460da31fb04ebc619da0b6307118108c79e30d9d055182c4a69e304090e8a88f8413560b3b044383a1c32e20b6d0464836b478c12b718ca78739a66e30af9076248dc615ae0ab505cf4b5c61cb21cf89ab8c2d8c2dde0ec504fc82c4c1c4e22d106934b9c611da0acb0765824cc1666090b02258382c1baa0e65020e833f427a128718500834442c9e0bd106b4865326f630a0106768371c084e08ab05d582e1c10b60899064c8e6c61bd20be91bb04c6c6311a0b6290d8c748c3f313eb1858282764119e10c504ab82be41a221e4f07cd4f2c608120e83048d8376c158e0d8905418381416b13f318211828b41de9373182048246c1bb60d8907028354411b13d3186e38289c1156086b07958286c083612669098c22ac13560bab06cd8111c74631d0b0dd089d8264630fab0dcc8367278630ced07cd8111c203a09189c18c25b4190e12ef0743480c636ce0e1105e84bf4648a20e050f3649f461fb60e3b05ec824e267a31b6705e848f461c0a0d889ee8c2f2418d92dd185398e94412660cfd0a464a74616c60a1b058d822ac10d60dc70593851fc14c52ad1850d8246c45a308ab04d58e34259a308b516084d3463ac20d889268c834417e138d186cd8371c088e12ce9068c565c08113f51820486e2c13620d8893a8c31cc20ca0eb307018372c1c853d5187fc8a6841d8a0df10ba482cea52a33e1104d582fac1f8e29109728c6f3c6f220df09328c228414a13a518476829cc1ce60933045982b2c1c9611ca9228c102416c6091b07438349c1b121c9904b64de4608120e710864860ea57230eb7059b896447b2316010d468349a6b231bcf11d0496463ade15ac9cc8c67441bd5299184ca826d263230a01067683aac1f36087b02238367429aa0ebd044a83d941c7a0f41051083c627123087b11f04a24608123ae105b148246140204090fa38541c390e09ab06f882fc4123609b11688c2ec46a230d89053883d0272230f6507a04a44617e209b10c654844641c209629f08c102416c6091b07438349c32e20b6d0516838b465c12c11820485a543a2a23e105f8837c41356091b0743865c416da0d4905e48362267c309ab11f0c111c1f8e22e096f0c102416c60b870223822ac13560c87048d8349c32e20b6d1d70c34b4125a32e18ab88362245c30ced10708541c12c60895064a810f412ba0d9c9070c649419d93f6186ce83f0c162537618d8b836724ec30ced07b4823a44d81336185b184bd41ab20a99074c83be417a20b130a5583d4c16d93e618481839941fa9366184a18390c15fa1a8e9530c22ac13d623a09130c4a8414013c6194e083b1258c30409055a8741c3f32156b04d583aac17d61d750881825ac346a1b8895d0c26ac17d623a187d882fc27b430ced07cd8111c3e9a1dbf080e4a68608120e7107fc876a27d430fb102048ac8417920dc904e48e2844782096d0643822ac1e5618749c50c33b416c60e830762861dc12760ee304558296c36792b218500810241d060d89050d8386c1a3608ab055582eac1b36093b07038321c1cd60ceb04ed83c1c198e0d5b054c8df041d8a0ff90482833c415421e0f0edf82a0a6f830b6302228db0430fe1af904b648f066d8218750e608381a6b83040905e48656c371529c18a6382d8a63830e050e1583b1412da36c18fc382d8a4d831a5f06ce4eb0608120949046482d2476813cc18676821741cba0c989260c3fc41ac60ae307e5828ac16660eb307b9825cc34d53b4185f8837ac17d60aab04d583c6c1d0e100d06644e50631a2134494a0c2ab414ca0ed490a0c22d46f020b8707c38111c1c8e08ab0555826ac10d609eb049d8381c190e0f07048d83eac17e2102706f84de06460209eb06f582fac1fd6) (ReplayFast.packedGroup 6 0x4010500833b472aa2eb505e281094133a0de7072f8237c13be085f0712828cc169a368d1bcc82f941e423195066082b0411da36610732821bc1596093302258107419fa27d50e2683f1a6d1b0401058283614110a0e85043789ed47eea0f2118ca833045c1a09ab05f583e6c1fb60e3b020382fc41be20f7104b882f645a1b040904b483ac43d2e0c9906c48318c5bf229d09706c102416c60b6b048d8236c16760d0707438349c730a08ad06d682eb416261e6d06c483c4c1df20b89068882f4415220e59042c83df479ea087106f8827ac11560bfb157a824cc14160acb132a8115255eb0a7305e5834ac6d093cf587f889304160604430565824cc14e60b730d354fdd608120d6305b182f941be60ff30499822cc19e60af3048582f2c13962fb504d582dac12360b3b068383a1c1a4e0ea71cc28d894115a0bad0589836241e260d11057182f4416061f9697dac2fac22d620c493dac317c468a0a6504d582f9417d60df306f8824cc10e20cf305798a312436b0d690708831625d6b04010500823b419da27551d1a821a418d20a690497832bc135e0b1d02178431414660b4d07128216c175604271f928de646cc20be5056583c841cca093318ca8112c19820ac1020e833f44fa93a35867682d8c7daa38d5073e825f416fa0913051982d3416de376504d583aac17d63ce493eac358c6cc20ecb05998382c16960e5507ce8224c1b9a0bc3082783c8c14c53ed585b18284c14660b4d0a258371c144e08ab043583cac1436041b12684e35614660b4d0cf785bbc55a211df1d8a8eae24eab0a0102048390411c20ce104cb8215c14660b4d1b524e55618ce0f4f05278363c111e0d4f05198a3e24cab0cd502214e956140239b106764c95608120b63073c825e415ce0c77076783fbc193e0d9f046b82ea4146608790762824ec16760f3b0455826ac17560b8707cd8e8c2532b27610e854c65608020e610ad283a025d2b0e831e6082ff24d2b0b051b5c83614170a088507428c9e414663094924ac39347fe138958b008a9841c4d309586dc8e452412b376505b74fc5608120b63073c825e41d893b15820482d8c119a0ccd04978397c16fe08ff1c184e45608120b6313ac837cc1fe609330459829cc16e60cf3057982f2c1a5609cb13f282334199a092f072f82dfc11fe38311bf2c2d34149d27e5867682d8c46ca3c65044e832741cfa097d05be8344c132e0a0f071b82dbc6eca09ab075582fac45ca0b4d06a748b961a9e3ce585f88e39412d20f79082b4e39614020af9068885fcc15622f658ca682f426ecb08db1b9882be41a22085899b2c26ac11b52365867682d8c15860ec306e1823bc44ca0a6305e382aac14761e969b32c280408120df105f88551c43e1226585a683d3a78cb040905b18b6941cf209790573831dc1d9e0fef05d783b1412760b3b0455826ac170e0f9b124c4b69614020409155283904128208e106708369c754a36a585e885fc433dd3aa585a68319a554b2f790500833b4624a08690634829a4156e0b1d149288296111e3f25820482d8c218a3eb106cd83e6c115609ab050d8f2c46e620d8904a98703a524b0b4d04474c496140204091e1282d0469b1362586b18114c57920ae3050182bf408853c259b82821d4678a2fc504378323c604b19ef08ef8ab444d712fc5974c8280419da0bc502128b712678b0b4d06478363c5d312dc587f8810247c8a28c51062826ac16d6091b059d8341c1d0e3985045682eb41b120b8906888342417a20a9107644a316468a09ab1062c3e6c1fb2096909028376412320cef057483ce2468b0409048d8256c1bb60b3b06838221c1d0e0ac715c24f9160812087106c7837c413d60deb05f5822ac155609ab050d8296c1db60bfb05838231c1c4e0907059d83a1c6d0a2b859cc28b6141b120e050e154b61608120b09057c8f182730b0b6317e8825b41dc6090519b883cb26d0b0ff102048358c16c60f0d064682eb41b5a0f2306c482c4c17120f13068482b8c160615569b82c9be410de085f05268cc1608120d6305b18363c35e623f9062f8299467f2087106f8827ac1bd60beb045582aac13560a1b07138229c167622b9022182c0c15c60f130589824141d8a0af906c483544309933f988ed8592a47f32ba11afc4f7e61d462df986d682c326bf30d6305b18349c194e0ea7115c8110c14060b0310ec49be6392630f9107c8ab442dde19ef04d58341c1d0e2739147ccba64191d30f9974c839ba41f30eab09428b4e25ef30a5706ab82b5c12ae237895bcc3dec136a3e1091bcc3a0c1cae0b4d0cf7826ac12360b3b07bd8341c110e0e8704da89ce468720dbd0b524c9e61b520ba9072b4f1e608020b0504ec8b56431a23bb91bcc884e41c2a0a15069289ee619420e809ddcc2c141f0a1e0505e5828ac12660eb307d9837cc12e609d1050a83f8417c21c309b5cc5a6c4eb126b98b778eae613560d07074389ce245730d6305b183df415fa0ae30229879b45fa20b130222829b408460f92939cc2804081230d90eb7837c42a8e3510969cc3cac1f5608ab04358371c1c8e3f98909ccb0e431320a730739824cc11660df305658392c2a9d3c3985a68ae4258733d0907684d0e619da0f2b07d5822ac10d60dc7072386e841b3a0e6305518368c3cda2fd107028a7025bb319ef04d58246c61b229d988ef8934263b30891066448766579210c69f6cc10041c2a0a1504e0847e275b31e6f047e87e6a65b30879174c48b6608020e150e8d8285269b30b31079883cdc1de230d985a686f3a41b308ed04858112c6012041c93acc100411da0e15050a824941a4a219896acc7e6c15fa0d630799844fc2e3608b307018696a5cb30a01020482d3433de2ad10b7786f3c23be1d6f06f8826ac1b120d070743829c479d13f99852686e8453e1379984768358c1be60ff3090d824cc1166044b05e58272c12860cfd057e841aa433309650732854825d3339190db3880641aa20e0505e88e26413560f9b0223892666bd22c189c4cc266c12b60ddb059d82b1c1a4e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ab055582eac10d60e7b05438326c16f63a689119c102416d608db07e8836641aa239629419c26ac4129303399b28366240670a010676831a4363137d3863882d941c193bd3820482d8c12360e870bb082334199a0e6c92e9ca34c363a17ad1aa9843f243a7040905b1823341d9a0abf07b683294190e0a87045582aac170e097b0f6a8787251a717ad0cf68748c35913f5386d483ee41be137538767824bc195e09af07e78223c74a60fb909ae4d54e1a5a0f6c92a9c29cc1ce609730499822cc1d660acb0725828ac35953a5386938e14a54a7323107a04c94e1a2a0fbb043d822ac13560e271c29c580473c528538676874e41b8e08ab04dd82e1c19ca0d9d055282452672719ef0b778ab4461b211df04d5837c417e20d07044383a1c204d2e93820083fc41c960d4b045983acc1ce60ab30684861841d012493820482d8c1dc6092d1ee8825b27e2708b516f08e78c442609ab043d8df8a66270b6304b18398c08461e389a89c102416c60dad05d682c4c1b1204230d0e4b84e1b4a0ef49b09c10b4194a0ef49d09c2d8c1fa60dd305894884e1d5614e904d58246c1a4e28910cb84a04e194a1ed50a9d4804e177224d09ff1c33b4251e37e38500833b4192a0895055283a947bc7391106ce4b78e0812091b16744978e1b461e249cf1c246c1d0e0d271df8865c27dc70a010204867bc61b216ef1568826ac1be20bf105b58341c1d0e15470f1f829c415421ca706c44bd8e156a21b1163049d8e139a096c9db1c2d8c1d0e0d270dda48d8e13563d63843d88a243e99356385a68263a4ac729a307f84e58e15f20d8894b1c3a8c1625316398d88562242c70da916084f98e190e0e870455826ac14362a6385f58925264c7045104418375278c7040107f883b4413a20be107f084c5260c70ab517f84818e1e560eab07d5822ac1356086b06e38349c1c8e20e10e438258c75e23ef111a24a68e17960a2b049983acc1f66097304e883b4455470fe108c24ca8e1436091b058d822ac1356086b06e38111c164e3f989051c33b412d21129064c824641b3a09e9062e89f4246470a010676886d4787a0f409291c286c12362131068d4c48e15520f29100c836225c4709eb058d892524c470b05050c8e60c14f20ce705db821dc159e0def048f83c7c1d3e2b8304ec8b30c19fa09250547836a41f7225c30c6888d0c29320e3292e1c1004160a2383070a83e141be60ff30499822cc1c6608731961c27441da20be10be24b30e11da0a8f06d483ee47a8618d1071982acc12660eb305658352c083a17ab11a1c2b4c5cb13d4386d78f64411da0ced05a6867bc1356091b059d8341c1d0e2739079583eac41f208ab04358387c1b8e0e47071286e841c2a096306f9824cc0896041d07ae8789257070f5705d48b60a470709250d344f60e3aaa0a3a96c1c36bc6b070db912c1c28cc5d3139839e41838c41f4e08b707db829dc15ee0ff7048782cdc1b520fb91e1c4f20e78f22695192a8ac0c14ae0e37069b8369c15ae0957043c8395c1b5238d49581c280408120ba9130182cc41e6208b1079b83ee41de20deb0555828ec6c071f1704db4980e160a21fd05c2878145ab20bcb07e5810ac12660b330459837cc14160acb06858392c080208ed0df5810741cca090305f28290c1a4a0b9518ca82484601121fd86dc833b416c63e4d043a8c5f4153a0e9d056183b0c1426085705198293414c60dc705e383f1c144e08ab0555826ac10d60f2b050d8241c16760e87020d8d9941e9d297d86838d99262fb0a0102048fef41c8209410470833841312099705e8825ac16d608ab04d582e1c1c4e0fc70b008fe627f7b040905b18e2f4119a0acd04978397c16fe0ced0527839341f620bf104f5837ac1fd608ab055582eac170e0abb04fd8216c13ea0df504ae836743a520fa49c5ecbf7414020ced06c78223c1a9e28f904a283d140866160107138249c1a4e08ab0555826ac1b360b5b06a38276c1d562e95141e8c65411820f4106478f0f61bd209511e18822641dba0cd8941ec28041c420f4110da8323a5fbb0a01067682d8c1c9a30dd044e832741cfa097d05be82dbc6eca09ab075582bac17d61b8b05f8837c444c23f5105d88386c28420f4105558655c12a209db0dd54c376712a0a0106768fb341b8a0bc5021282c14795a08850542821bc29663d6d108e8317c64ba0be506f983fcc126608b305e58272c6609325d8200824941a4a31950490834841642205d04998cfe240bb0ff10204823b41ac60df305658c4744e3a041d05258392c12960b330459832cc1d160e730445836d43e420a0d0456832b4155a0f230571834241e260afd05c48110c3e1e0a030455873b4143623d0938ec358c12060443057e82e5415c63009045182c2c15ba08b304654c476703a08ec908ec100411da376d05f2824941a4a3195049082c8467da0933056588fe4703b0fcb021582ccc11660d0b0725810741206300905ca8110a67db08ed06b1838cc1216044b07a582f2c41b2041d11fc82e541b2a090309758f9841d960add0571822b416660f23049582c3415260bfb05e1822ac1b8e0a629bb6c37cc1fe60933045982f2c139623f89eb6c100411da0ee50790829941cca3195062f833041582286d04998282c159623f90215822cc1c96041d067e8995427a1286d84768358c08960bcb06958107447f20cfd076582ccc1c160b4b09e8839541f3a0cd5046a8273417860893077a82b8c13f60e53055583c8c178e0a629e56c1004081208ed06b183ffc6f323661056583b2c12660b33022583d2c17960e0b07c582d2c479a0ee5079083994632a041d066082b0419fa0e5507ce8273417860893077a82b8c179a0efb04fd837ec08a60b89045582aac1356086f050d837ac3cda1e3706c448f36080208ed05f2824941a4a041d18ca8240c164219da9f66c280408120ced1c6a821a418d20a69058e843147e4a0d9b042d8d98411560bab05658286c1fd6093305f8837c41e160a8b04d8821c41b6a0d8904b88703c145e0f230532828327c9b) (ReplayFast.packedGroup 6 0x1cd1065083342758f2b47071983ccc126608b307d9837cc19960acb0739827441da20a151da382b541dfa0a429da3caa8c1fe12b4782008e11c11660ff3070a82894528e2f5b045f4a51e080233bb059282efc1a460fb102168ca8c41f20bf504fd87d5440252c4782008274470f60ed09c23c100410e60e730768836441d02394111dd49e1e67260e3e9dc3c10d4166a0f35045f8a1ec1c7d2d87821a83cd458220e3e9cc3c36e45af604351c8389a1c116e0a7715c849a1e129e0a8f05a782c141cae09d904478363c7ef618d105c78323c7b420fbd08ef826ac6f620d2704b1856b41ef20a2315b8877b26a0f0d2d057c8c762720f0b051f038c41e13b20e569083caa2c11d93e07859b8253c169e2dfa9303c38cc156609330759837cc15960d4b0aa74d01e179e08b507e74e01e1ac62d5911fd824cc1f660acb1e318250c12e62dd1057e85ca247f70a7305e5896ea5bf70e57058282a3c7ef6169b177d83e147df725530c4c4bbee1ac62cfb05c7822d41f1e25631ebd8781453752cfb84768fb6445b20a1504e88399433920fb29fbdc38cc1e660ab30b8d824cc11660eb305658666a7af732c302004b5ee111e0a8f14bd495ee088e0fc710884a5ee166e3c7a98bdc8d8c42f70b3b0743865c416da040905b18c58c2b1208d30b864f1ee169e094f072b8363c7f75387b84e089ee250f72de11b1d8fc4a40f718991e314feee2bde3a531add83e3c78f231bb05c74ceee7d660e8091ddc3fc41a1209350c304d6ee74a61e8492ddc358c78c629bb998485b126377040912448f58a7d77092305118f3c26d770f511f6d8d2ec179e1d0704d583e6c1b7210c49a5dc280419da2f3b06e282f14417723710a7c82e7a5e770db91e1d4dcee192a0895119d8288416ba3de2919dc28044a760b1907d083d024a770ced1b1d83254112a0b1904d28b8ee1c7a0d9c9b1dc4a3c19d9263b8ad683de412d20d111b59488ee41b60dde9e1dcc18c77b52c3b8204861ec44c209eb04558286c15360d89070283544175a389a9dedc5bbc33de11df1568826ac16d6099b04ad8376c158e0d2712f4831ba7db70fff057289d6c1a860f97068783abc133e0edf07bf82ffc1dfe0ba9186d4a36e196a3a52986dc28cc7eb520db865a8ea2a7eb708791bad4bd6e7d6611049badcba641edd275b87ff8e96c10fa0e970207822bc113e0f5f06bf837fc19fe0ba905198253c18f2365b85a68b66c71a93a5b87ff899ac15fe09ff044b837dc165e0b1f06af825fc5635305b8500833b411d20f6915294de6e3a1612e704b7833b458320b69020c836725b370a0102048477c55a21bcf0eb7837c41b120a7104e483d04122236a4954dc477c33de1bcf05f8837c413560b6b0eba4e26e12e20a28944dc389c164e08ab0435824ec16363d1b07624ec6e74260ec4958dc3ffc12de0db9128d4f46e08120aa90794836224a37040918918edac1e222a1b19e882544583209ab06938e84a54370a0102048a7ac67d637eb06a8825441e820d69160c826ac123639630b274dfae17a20f6b05d583cec35e933eb8222824144d662f6a96f5c280412a209590cfa83d0253d7040905b183cac1d5608ab04d5825ac16b6093b048d8349c17a20d5106c482be41d8a0905072c82c4c1bfa085897b5c2dac12360d2714944edae1ffe0e83072783ee44ad60eb50d4683dea4ad7316b09a686a3416d5316b820483aac2aaa09ab0584847d24cd70ba91bd5810d4196a34e913118aaac1f3e0cbf07e78287c1e7e0d3f050b8c6aa5f572e9511914deae45562aab1b058802c1f3e0cbf07e78287c1e7e0d3f050b836e4435531ab9ac1829ba43570a6f1b5584af44d6536ab85b5847d436120a309555c2e9c40160f769155c26544e553cab9ec18326259570a010676831a43fc538ab8500810241c8209410470833847c560fd09395c280408123bcb17258350416820a89050782c3c62560f1104db4c4ae5816342a9095c31e413e13e2b84b582dac1ed608ab04d582eac170e0e2707e38261c3279342b8518825ac1ad60b6b045582aac13560b8704bd83e6c49953bcb8500810241c82094104708338415c20ee1074482624132e085707e8825ac1ad608ab055583b6c170e0e2707ad825ec76960b669265c33b437423ff3043c8326417d20d9d05ae8f30416a93b4b867682d8c72960b1318a583674120a0be906ac4e52e125a0dfd07aa4c52e13fa0b6907cc4f92e085a0f6c9725ce92c14662a0b11d94e92e14663c4a9525c3a0c1aaa3db304aa4f12e08120b6315058be2c1cf20979076783fbc193e33f297c5c8e2c11be09df16f986b2427120a3091c5cb62c7b17087908b94b62e431609af1d29826ac1f36087908624862e75163e8b8de0826ac1f8e08790a254ea2e442625d29545c285445b2131a9145c2be41b313c8b821683db4190e0a8704c3822ac15560bab04bd83dac12aa0f5505d282c44501604309185c280419da0dc507e281094123a095506aa83bd41e221ec89705c2d34151d360b9a74834d4082d3a0b85a682cda54170b4d052783cdc1d1e1af29605c28c412d608ab073d83a5250170a010abe8102240170d3513114ffce10f212e697f9c38d42d363eb293f9c3ef410f20e6295f9cd7cc3c3933f386cf88fce10f21eee9ef9c21e43fc92df3858884fc26be7097b12f9c7d441ed939f38500833b416c625730e0e82c4c1356092d075583e6c088e0f410bd6825441bd2096b06b5822ac15560a5b076d839ec12f62d73054c83564148a08990edf844625ae70f1106fe858d24ae709050500833b4383a09ab07558111c1e8217ad04a8837a412d60d6b045582aac14b60edb07ad8356419b20a9906418f6841e220d9d06a2827f416d20c5891d9c21e476293db3878883ff25b6709ab1ad9c3aac1f3604470e8586e8474aa08989f59c38d412ca0a149b59c593c4d6709ab07cd8111c414532b38204888cc13560ebb1599825ac1ad608ab055583b6c1eb60d99022282be43df20d589599c10241fa20d5106c482be41b320b5b07ad8336c15b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26229b9fc34f42b8a0e6302258392c1a960933045983acc1f660e7305598e0fc1e7e243f071b8326447be33df0204825b4175a090d06c4826c413e9243f8c68881ea707f042d1b7b82dba607f098d04c58362c126608b305e58272c3c0a366099efc38b4587523df8500828841f492ddf9335838da6bbf266b046b4977e15560f0706364a77e08120b631ab7834f45ebe0a1305f1821e428960dc707e38289c115609ab043582c1c1d0e041b04b68f7441be12f5f85008102440be0e4104a08258411c20ce1077083e9c1cce0ce704f383a5c132e0f971f978571410f2044b07258352c126608b3075983ecc1ce60ab31a778da941b4d205f867682d8c433e0c9d043e8244c1a260a9707fb83cbc1e3e0b5f05ff8dfdc4a9e319f9df785712433f0a0106768f87c138a0dc505e2826741dce0a7704e7837bc1fde0e5f07af83b7c1f72311f05cf8571408960e4b06a5824cc11660eb307d9839cc156634ef056b832d457e1311f845a8661412293e1f8500833b410f227ef0434831a41d9e092f068c8366c1f36085b0455826ac17560e2707438109c6626096c93f7c83bc53dd3bef82258392c1a960933045983acc1f660e7305598d3ba53df040905b18dbbc1cf2097911f94dbbe654620f91977826ac54c532ef87438349c12da37b119894d3be313218d107688e5041b222e929077c102416c60ccd0566825b4150e0e870555826ac13f60d231ffb4d5be08120b63180789abc199a0acd076682bdc1c5e092f048f8297c1cbe0d7f05bf83dfc11fe09e304b682a1c1d0e0aab04d5825ec13f60b4705f5821ec6d5e0bdf12d7832d4501e0fd692d7ca03c1fae0c791ffb82fc41c460af515254dabe116a21d29357c28040812352f0470833841dc20fa707338339c13ce0e9707cb89cbc7e5f0fe70652822d42de1272f94078369c196a0f6d04c382eac1ed60fd09a97c2d8c699e0a7907db8333c1d9e0bef07f78227c193e099f06cf8378c6d9e041f1217832d45b9d242f87b68321c150e0e87045582aac13560e7b047d825ec13f60b4705f583ed46b9d2dcf94078235a6b9f280f046b831e47fee0bf1071182bd41d2a2a4a9b67c22d41eda0c870743822ac13560b87043d8a04a699f0a0106768b93c4a9e274f1aa783714178a2cd705cf49d3e19da0b6305618270c127e3613045a8ddda6a9f2bd71c074953e19da0b63073e835f4147e08b515f94b93e19da244f064e821f41fee0f2f078f82d7c17fe344f94078dfda489f204f07d48273c155e380e9027c9e3c138a0dcf056f8e03a4f1f2f0f1ec78d63c1d5e0edf1c074f63e115e0f5f1c074d63e691e0fb9114782b5c196a28db07b6826ac150e0dfb0555825ec168e230a9147ce03c12ae0cb516554d23e411e308f1c07822dc501d308f853b8a03a411f0acf06f78e03a5e1f0ced05b18350c158609c3048783a7c1bfe0e7f063c8512c178e0fc70555826ac13f60e87077a83db4144a0cb505328fdec2d360d370c6881052481f266b069b4e03e18f225f69407ccf5c6cad300f864b8365c69d13ff79709859c25fef0aab070d4dfde19da0b63044e839f41afa0e37065a8f22a5bef0ad7069b897de08121d6f186c8ca8c1be235c106c44bbde2b7604089b7bc102413d60deb05f5822ac155609ab050d83c6c1d0e30f7090c825b261ef09b11a83483de2632096c9fbbc61ec44c12f7785198fa2a6eef25f304fd49dde192a0895044c832641f420a2107a04b5de08120fc705138412c1356086b07438106c3fe52e7784d383b5c2fbe3b369d3bcb25c5ab218d0993bc100452820a6513288375268ef0409048d8256c1bb60b3b068383a1c158e31c106c449ede196a1ddc9ddbc280419da0eab05f583aec1776087b0223895ec2a0e0bf106f888384656e0f4105d083c5412ba0c64995bc280419da0981021083c54087a0ce49c5bc33142c020e27069382c9c115609ab04358b88a766f0a33050082c1419da36bb1cc38cd9c69ce35d7188b821a414d208b70567822bc1b02095704ec88f5c77ae099507dc84314486f0b9b0555829ac1eb608cf07bc8721419220d9893ebc4d7442f53bd799eb8af5e680e375299ebcfdec31a123d7964b8dd4c422e34069aebc2804160a0ced06e282f1414ee0def07af82b5c13b2169b1fbd8d35c173e2757166bcdd5c1f3d34d78582863445fe6210716cb8b3ec7a12092917494dd5e116a325293abcf1e4173e0fb919abc3ef41e2a0c7b053d82eac10d60feb02138316c42af0bf104b1828e41931365796cb882247df60401047683b441b220f9117498ce5c12660acb072184b2c12060a2b020e83acc75b209731e4b4ce5e08020e3305398f25a5b2f040105828274c1f0a1e050f3782f2c14560933075983ecc12e60ed106c883e44792f23bb07404b25e160a2d591d8b83e143c0a0bcb0515824cc1d660fb304b98f18a762f0d631c038626414e6097316e8824cc1d660acb051584c2a622f0fb91d444845e542e26071e848805c3132169b15f34a85e160a0f850f0282f2c08560933045983ccc1f660df315f34805e14e60e730499822cc1be60e4b10834af9e1c2a2c47050a48f9e11da0d63063e829f417ee0a37052182b2c13960dcb0eda824cc11660eb30630829cc1fe60c73092d8385269cf04351add826ac1d56087b0223824d415ae09570b12828d47fc609d699b3c2c1411da0d6305a183d0c11860cc304718338c1c1e0eaf076f82bb41dda0f63049b82764784e0fb916c389e1c1fe20a610c688218418c20e33069983ccc1f7209330599822cc1f6609f306f98322c171608f30779839cc31322927045f8c49c15a209e11a53811241f1209751ac882efa694f040907ff873441f9a0ac91a9382f941cea0a6505df829fc6546042d083f8362413623b409a93c456c196230d905f84a49e132a30249893c234408a2156f077482e24379e2e5106f883bbc10e216ba9e13c1004160a0fb91dc389e1c758e0f850c4c834a412520a730739824cc11660fb306f982b2c1e660e15050a8250c144a2947045f834941f2a) (ReplayFast.packedGroup 6 0xf3518cf93042baa30fff32e08393a9aa30fff1ad9826ac16d6091b059d83dec1a4e3a1339c8833fc1dfe0f1704fb8393c08120d6305b183ffc8f220ec506fc83fe4120a0e05057782c4c1b120f1305c490144151a0f8d1f6d83efc2b8a0a4b072582ccc11660b2b0739810aca72218e0a028c280408121bcf21a082fc41be21867072487cba8f230fff35c8825bab7230dc10f1f5ae46081262111cb15ce466cb628f8a9c8c2b8c3c0a0ca3075682c0c1ca56d9184c2832e29b230fff07d48399c196e0ccf04e7838bc1a5e0f2f0557828ccc521619187fc9fa428323569132085fa46169a669107318268c6ae22e50ab48c241428fd669186e3822ac1e5637b0ad48c5d845b66091aa548c28045ca20d710efa58a4699220879364882d341e1d6c9196ec83c3a992308c5129185d82a9230e270593822ac10d609eb2e885a24608120b630516838b43fd1609184a283d140866160107138249c1a4e27b7045582aac13560d9b05ad8351c13b60eab17d558c461bae095730c05f4465eee0d36ae88c2c6c5ded6d11849d9944416757511864383a1cca2308ab04d58286c17d62ef6b488c36a41a9a096cb888c33b416c60e7d05be82dbc1f7a096907bc8326426aa0b98b308c280408120b310458826dc1f7a09691e5587c5ac4230e8306a88cf4408620f11075a530461ffe68112990810dac823091b059d8349cfb823b1ab408c3ffc7db60a8d3af082cfc10f20fff0727826a4cfc24341083f8e84acfc30fff07df83a341d7e73e11d098b66ae7c30e27069382c9c115609ab0435827ac16363ff0baf0c21e4c3c23a1307138349c115609ab06cd8111c1ffe379ab0f0c3ffca5c27ce107df83a341d7e0e4f050081024379e11df1568875bc1be22d1105f854b86b9c20fff21a08393af9c30fff2670573861ffe78e12670c3f7c1a6a7341021b826a41c9d78e185d4836a41cae0b35248082e3aa1c31d3b10705838610d60e471b1d5fd8619da363b064a8225411320aa5171d59d86134e093518075ed867db60ad6adb0cfd4c17e2097105b88280408120db1075886aa2bac36561071883edcaac17561b4c082cdaaac34341059b59586140204093f90826ac16d6091b04cd8256c1bb60b3b074383d1c158e0d270653989841b8e0bc7045582aac1e560b87051d9bc84c0416261b2509b184083e434105c75b186a8c20bef21a08263aa8c344613c308c03a88c37b212c305e1861a7a5ca0ac30d72841a7a1ba106de82af41f0e0a47072382aac1756086b06dd83fec15f60fab37509f6847e2a434105828253c620e280f072b5f68616c60cb51f8a97a84176a71a1050083a8c1b5a0b0d044682e8411c971a185898288c1d0625e9128c8d1dabd430e833b505ba86133e434105a75da86f5423b631a898bdac08057aa18751836b414c6096d2b8082dd43cae0b0d047882392b9430e6304b183a8c16c63f150a3f5928614020409059883cc41912266905c3822ac13d6212b079b5fc86088e0fc73b905bc86166208b11b015dc8619da1ba107318978c12c57b21853c90d04151d6b21821f9a604207e043ea990c3cd4501d632185b3825a41ef230330fa65b486170e04470723822ac1356086b04b58246c1f5618f4a490c286c12360b1b0455826ac10d60dc7022382c9c4be17621850082e1c1f0e0447045582aac13560fbb06438371c1d360dbb069389fcc12c633132b808ed8c12da0d050551823d41e2a0ce505d082684145160218dd08dec2804308ef0f4b810ec147608ab055583cac14360deb10095ef06337a0a00ade0c3cac1f5608ab04358366c1c8e4dc0a1e0c37a460b57dc1820482ca419520d88a6e0c33b43b7e101d064c5970618f235b304d58246c1a4e3a130de78a762a38341c106bf89a22838308ed06b192d0416860f43046183dfcd3020bbf05198c36423be35b31568837c417e209ab0438832c4384e0f7b044383a1c1a4e217b091f829fc766e0d3d1bd88398c16c60e8304da8924c14ca0b1305068354c1516096d04998273419160974a5a0cc67c501d734187ff833fc1dfe4900a1a0d7504357e1ba0aea0c41fc357e3d3112f85d50608020ff1058283c041ac20b6107b08325c152e0d970700824041c2e15c505198112c149609330599826cc1f660df3047983bcc1a164b8104d38334415a209e506428261433de30d908ef8ab4413560df105f883dec110e0e8710bd821c4384e6b81020b8924c64c61417098b83ba41e460cb907b35ae061d062990a5c0c3d441cc22a9b186c8477c55a20cb506f882fc4082e1c2707128245c2a7e0a6507f25a60610ea6181047382a5ccd016181820482d8cad020e7904bc8327ced030a3311f955a06d60266819c5b98a028d0309eb020d822ac10d60b8707138289c53e16281ac40831e452a23e63065a883e465462a630b778c3641356297cac40d82045b7e0c793840cca8cf6022a62b040c31e420fe1abf1fbb8106c10d60a271fcc55c060812091b0743883daf60309ab07418ade2d6030ced05b1821f412fa0b7d07fb83cbc1e3e0bff070e834741fc60a33063c896fc5b7e6601079f5240674ee15c502258392c1a960933045983acc1f660e730559890facc033e6316ff834f4c8020f2b0655822ac155609eb06cd8371c138e0df1044c8398c13720862b200c2804800208ab04f58366c1be20bf1044c8368431414001850d8a98c13560b3b06838d9940836086b05138348c12c52dff9d3b838dc6cfe0e2d1bbf89bfc11560a1b1531826ac6e6126ff85008102413d60dc706f882fc417620cf507a08298c1ae20a710431836245fee09c69bbfc10241e560cab0755822ac155609ab04f58371c138e091b06f882fc41b120cf507388542a6cff096d1e3f83cac287e08ab1ae084efa78ff37bf0455827ac12760e070643837c46cca35c112ef8386a6f7f0409050d82c1c54c60c6d04d582c246e612dbf84ca810b453bd25bf87fa8fddc13d60deb05f583fac083608ab0555826ac1756086b050d82aec13f60e87042d8289c6e7e344f07ff83cfc607e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d612fb45eba61f4e70e91d9b5aba61d2e6570a574d94a417cd72e985008102469b248e8a174c21e4ead17ce98204823141d520ba904548369c14ae34d0a274c21e46d4978e9871883e9c1aee48e9843c96ca2e1d30b373ab0831e4bac213debfb4c7a5c136d5f698bb0985a2ded30fbd04b18371c084e08ab05d582e1c10b64dc105b352da616c60993074983d52c6d30b1b1568821ac164e3a12b6b4c3ffc98220fdebab4c23b4c2d20bed07f696ca41c7e5169045f822d46375516984ca941a2c2d34d912ed4827bccb52098eb734de1a4a8d20ae521d499ea4fb5265290500833b410d20c690534836041f9e08cf065a83c4465660f790da4551a6c0d20957229483b5af0d3099527d4981a412ae0ed72834c3ef4e3516069afd482f3c156a3df2afd4cc18c4b060c6ea7d4c2b94875247a933d4c299c9b1147a98500833b4fb524b290434831a414d20b1d105250ea6115e6528bed4c255cef915da9b9949d6a49b530a592c945d6a68b52088f32d4c2964d25145a9ad949e2a462f60fbd045a9c6a61402040905b18477c33de37b104d589fcc12c60d273694922a468ee3ef1075182c24170e0b131228822ac369e0d0d06cd832ec1f760f15064c8288418c978a99d4482e3ab1530ced1f5d82d8a915319ef0b778477c1356088707438349c081234771bd882c241cc63481344483b12b6530ae5050c92ca614b26170b994c2b3c1bde2ad108ef86f3c40260a8eb694c2d8c7f32042314b19d882ca530a1934b8514a613ae08b518bd564a61b1e692984769d8a413da0ded045783d7c1bfe4e2926c4810fa9c532f6333e45d8a619da0b6336649d42414020ced3c1483ea410d20a690533822dc1b9e0d8104ab910a44fae10c5045a890da8853497105e75e0a614020ced16ec827141b8a0bc50773829dc139e0ad719ab925c4173d77c9858283b64c76167c982048858c59a266c939e482c24428173c982049eb24412271c905f8837c4c3920a7106c48246c163609ab04358111c4af60b271d785c72613d650e123405872614020bb107a083cac40c608ab04f58fa841be166c98d5f88384ba817ac99a3b826ac1d560beb02238eedc17e20df1107092484384d6cc987a893644da1258c904e28373c41b63ee2ac64c280419da64490434831a414d20b1d0862880cc1b360b9b07cd8216c156a0cb5045582aac13560bab05e783f3c14360a9b07ad82cec1d0e0feb021382fc41be20cb1043890524085e09b10c608f2c4120a4108a0a4c3894b8920a2f0746829947db60d3d0ae28258c1cc6044b052582f0c1e46093305998322c1d1660d0ae24c10243c0e3cb1072488a2c119d6449bac48280419da0b632ec482f14084a044107cf832d43c7a39e30dce8b5dc2ad61f9916f9854249ae20b1304d5810c415d6040706a88f7e421720cf0aec4cbd8c44764d89850c959c2eb13099518128280419da0dc505e28109408825e893c849c42416c612f9298457a2610be20bb314496a24de12347704d58101cae115a89862f83a347db60d3d047c9efc2c5130409238482c24de120c5f07468fb6c1a7a708904d58221cc822688984828a70448a17089857582fac1f360df1044c827a419e16f098adf822ac17f65709b3f883dc434c547099ea89efc41a7a36bb074699fc418bd53099ea89a024b8120ee315d0862dada130ced05b19d426153a0e9d05618370c8041790984d8838b417e2399104fa5c426c1e27511065a8f92a82130a010676831a414d20f8108628366c10b608ab05d5823ac14360edb07f5835647ea62ef706a8833c2b813040906c48286c1c3608ab0555827ac19d60cf11fa95a02608126ff106c49a244143617d7045583bec7e616ff185b1838143eee289b0e2559fc6c1e25af129f85efc668ee09ab05f583e6c1f8e2156a9f8da7c468ee09ab05f583e6c1fb60e3b020382fc47ea60bd904b88b43410dd69f18adf822ac1c4e3ac10a6f587c62c9e0c5904d583d6c1f360aab048c835ac1a760bd104ac83b12b5e309050751836b47bf2139705fd83fec080e0a0704b8822ac155609ab0635824ec190e1f0f072d8249c1bb60eeb0d86583c616c66d113a8895244a6e23f310589824141d460dad1efc83b1417f6100d045587c3aa6e30efb04fd822ac15560a1b06f58bbda9ae30b630dce87de43a116571858282764968179718582827649201697186dc985c292e30b0504ec95d42a2e30e4d34c0585c61ffe5671072282d14b5220e4f3b38cb6ccc82156718582935448ea20a3336388269c13b20f35180782cf410ce3e8934c09d502d8e30b0533d8828dc13b20f3527d888f9c1a7a094f05a6867bccd2209ab04b18349c1ade67510ef653ec6151a094f21a09ac82cf630b0531d88383c126e09d9079a82d3c169a51c0b1d8c10041fe20b053958824c41a620d01062b827641e6a7ab1059b8e82c766e0d3d0ae299a44c3220a4b0731836dc16660f23047983bcc26ca16babd58c2a34166e756121a084f7ae5630b053f1882764170a088505428355cd1620a8d072b90d042fbe708102168b7dad1630e5706b182d8c169a19ef1d9b826ac1a7a15c505c183e0c1d0e0d2733488112c14960e4b07318258c12660b33045983c8c17860e2b0595810acd262045306a982b8c2cea096cb498c358c16c60b1317e883c4c115a1f28bf18d5d441c6a0b632fa88395c169a69810cf790d04c6223b3704d582f5c1a7a15c5048d83a1c1a4e669102258292c1c960e6304b1824cc166608b3079182f0c1b660d7306f98322c1c560bb307798342c1d160e730205810ac3c0a44d130c882d5c8322040906b182d8c1af20d931a4082c4c68ee0d8916f18114c132a0ac904e682b8c152a0a9305328260c1fca0dd50592829441fe20b0506b18df4c18e20cad05568283415c60d09053a831d416f20a9304c187aa464ee0c8536c85134613ca0de5186c8fd4c17e208710658983461c1a0d75045689d8abea30a8d072b9a604868217deaba8c3cd496816751ab4882d8a8ea30b0507ff833fc1dfe0f1704fb810dc13b2) (ReplayFast.packedGroup 6 0x8ff05d49491415ca266b0546828cc12da0c870743822ac13560b8707cd83f1c10f212cea922d83e417bd624587a68393a848b0b6307ff991141a260aff05d48f62aa88b7af9051f59116cd0a71852e428102416c60fff3dc2839e412f20ccf05f783fbc163e0d9f240282ea414660a8d11f95ee161ffe738504ff83c5cbe09738585d497614138a09cf04ef93a12bb0b6585055782b7c900a0a8d3e8859616b30a0a331ab190662b30b713926c8939e4de717185820083ffc19020a8107db827dc121e4e85a402828cc151a4198b342c10041ffe043518079f214190208b707db827dc156a5d04be42db214b90b0fa93a025b2161ffe5085066782fbc1fde0b1f06cf92014156a0a8d295c8107aa10b408505d49dc12810b0fff04ff97c161a5e095f06af978e2ee0b4d91398292014138a0adf0519821e46cb6098eb982c2a34860a0adf379c50c16e1720879251c5741608020a81053b8243cf1d1550585b183ffca20a0b6307ff8104c1d3e660504ff54416dc0a0913078f82bfc1a9a6038b702df8e4123e5404bb02c25acaf32117cb302d28141a9a5c05210293014d7b14a0587a78363c18ce0f373a9c5081608120989329c570161bce09773b9c5301611fe5404ba02c373cfd31540587ff83bdc81f14405867682534d6f20a9d35ec520161ffe61f905729e7e4eff20e3106fb899aca6420a56bbfcc3ffcc7f20fb7057b827dc1fee090f1d058ecdc1b520b36b1fcc3ffcfd3265f9057f827fc163e0d5f04bf9b5a2cbf37d7929908903af3f3040107ff82c04174e0f1705cb935e2c3f30ced05b183ffcfd3273792e7c82a7408260a13389c827faf5f30b6307ff8344c15fe0e3705198253410f20ba93acc573e619da0b6307ff963e4113a091305079cce415fd58f987ff9dde4a1f2773906af543e6fef260f987ff903e6ea72097ebfbcc3ffcd7b27e3904a68393aeef30a01020483ffc16820a89389c837dad6f3094d2c2c9c562e6f30fff07ef82e7cae71437984cb9aee2faf34d7905cf82f3cae714d799335985e484f235df04ab8b77c1fae0a33072b8c9e4169a3116b0bcc2c1413b20f3518078a03adcf316ef1f8a539e6151a2e0b05829e1e415b20ed904ec909e4a4f2041f3e3c549e67db608d73e3c509e6f6c20b9ebe3cc28cce8f20ed704ab9a5c2e8f30ba91f6d8f7cc65b20c6ebc3cc5c1480f20c97303c83d441e6a23e6b03ccfb6c146d407993358e82c7d127e992ddc82d341cae1a2905a683a3cca515bb985a68363ad7730a01020483ffc1c82094104b08238419c20e8907d38339c112e0e9707cb8215c754a49b8b4dcc28cc89d149b9a0dc810d41c6a65d907f3506e6cd720a17275c9af641fcd4eb9bc2c832d4d5d20da6b35cd5ce4f2e20da7051982ea418ce0c791b5254ae608120b633a5c839e412f208d7051998962e9730a33193c9e2e483320e56bc5cc31e4d302419921a08b9dae1730de704bb83fbc1cbe09df056b9bce614664198a79cc2e7cee73094d2c2c55ce60812593905b194ce412260997051f9cce6129a6038a99cc1024ba720989389c83f9aba735539047f82f7cea73094d38ac554e62e0a7fd8b29cc215c18ce0d4d256c564e615120a0f249cc2ddce273094d35ec544e6163e0d5f04bf978e2fc730f4d35ec578e61ffe6d69072783d348871563985728988cf2e20e3731cc8353ad4730a331d8a528e619da0b63361c828cceb527c3985618370cebb16c39820482d8ce8730e7904bc8367ced01443987ff82bfc13fe0b1f04bf9b5a415ca6fd8b01cdff64b7b20a3ebfecdc564d7b2093eb7ecc3ffc15fe09ff04bf92b641fbd47d985b58246c31e95bd9843c9c442d7b30ced05b183ffc95b20ac306e18384c10ae0b0f38cc827faebb3402107a75576610f26298b2ecc280408120fff28ec829041d127859044b547661ffe7ad906fb82c7cb5b209ab0693836e474260fbd08ef98d62f5b372d938ac56b661d560447372c52b66e9b272d9843c99842a5b30de913f858b6614020af90688886d45ec96cd987d598384b78174d9850081024d1b208e10570821e4c64168d9820482d8c1ffe5f59073c825e4a4b20b1eafacd9d641466087937cc82a7cef316759843c97544158a0fbd08ef867bc13560d2731accdec412c60e6305b1962a414460b870589822ac15460d9b064c90f0411314959a02883622e2b3040905b19e964119a0ccd272c82f7adcb3363b2dcc53966149e0fb90519867bc3ae26910bd2cc102416c67459073c825e4a4b30a33212c58966175223f2a12cc3a3c1b5223f2ae2cc36a4bb516c5986d483ee4ead17459b22c828cc85d164598562823149f317859843c97e62b0b30fff07f78397c1abe0d8f06d483ee414664da8afccc28ccc5316f99bab493e6655a21760bbcccab44bed157998e9d8d8eacf330b05056c83b64d2e15b998500833b41f36087b02238dceac733517106df83a3418fe283305f596d82eb330a0107de82ad4378209ab075583e6c10f62776b8ccc3d3c1b520c7920105066610f27a98bf4cc3ffc12ce0ab70767824bc165e0caf04d796a62f5330ba930b456a66524a0a33043c976a41b52088eb14cc280408124fe92c0c8258411c20ce1057083b841f4e0e6706738279c1d2e0b8107849f8641c8a0b45049a9dc64cae20fe6bb8cdbba4712209ab046d8376c1af60f47069393464bdd20ced05b183a0c1d260a5d05fe5346616c6591925b489fcc16260953046c564661b8e0427045582eac170e085b063d9fd82fc33497107f3874541f7a75e9067682d8c47c20c95044a826ac1bb60d0707438349c32e20b6d04c9823d416260f2d07a9836b450a60e3d07ac56066c2d217611de982c6c1356086b022383f1c164e7de90eb053fa6cfd20da705d49b7a2cfd36de93e7485d8477a60b1b04d5821ac088e0fc705939f7a6374258a907315b7a6c2d238ab06d35d7a61402040920f4822c416ee087907de8258c178e0aab051d9fda283d366e9377483f9abdd3085905b35bba610f26f68a774c2a3c18f20da9399459ba610f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x511504a283d14ece1511585008102433de11df0de7826ac17e20df105b592a44942a09c9053896e446d494a15a4ac81022e42b6b65058254856160a09d937929b054117a6fd8b60adbf6415ca0f350ee29a5c2c82b0b053af292f94a02a0adf066b82764af49501586769df94153a0d4306ff834dc92e27fd8bbf2c2c14af4a09d9056b8235ca3ca6bd9076b52f96160a09e707cb8215c1b4e09d926f2998141fcd4de5879a90192ebcb0a01020483d44175261e504a08238419c2085734dc5479615ca6798b0f2c28649dca0fef076f8277cde714ee5b5ec96b9417de0cdf056f9ed941f5d5ae5820482d8ce8720db9067682d8cf8720b052bd282b64a9ca6171071f55396cf320c6f30489b9a2f1cb0401058283ffc1102096105d38299c11ce0ee7068b83c5c152e0b972bd282b64d7b24ae8bdb2c36e4c1227a98b5b2c3b64117a6f24b9b2c1024088a0e0516f5971941156096b05ad98b6417320d89070c8386c37560aab04ed525960812666504558286c1db608d905ac837441aa20e191cb1987c2cccb0a0104b582d6c12760ec5313283e64a5b20918b132c28041ad2099917b25719608120a1b076d8362437560d11070c987c2f0cb0b0f2fd29fe92d0cb0fff058b83bdc12fe08ff2bd250196d5d269a4bfd2daf6416ed5fa58519821e41e6e0da9397455e9608120b633ed282334199a0e5f0519821e4149e0da905a68e0c2fb4b4d9104769a69417da099f076f9c4e41c7e0a192cd2c21e4965169a5847693a9413da089f04a7836a414660b4d063c976a29d4b6aa507f783a3c1b520879051982d34dcf16aa5aa5282b94e94a6f25045e821e496520d8f051982d34b8b174a584e290292a94b4f390b829e962894b093b059d83cec115609ab05d582e1c1f362994a052c28cc6ac66c5904c75bc961ffe65c52ae290c941c620ba7065b837dc141e0a573192925c416ed6325857299812864b4d91067683ffc924a089d054b83fdc15fe0e373492925c4147d6925857295ce2924b0fff2f12827fc1e2e09f7289c5f8961ffe6244af12dc8941a2e0af7072f823fc1fae4a2505469f5e415ca5244a512d25c4e2b1722587f89c09414120fb7053b8243c18ae0a331d0591094d7b20d76a212c2b941e6a55d9059b836a4f5d17025a1e299d84c78a0ae5051993f1492e20d36a7e2d5f1492e208d6abe2d4c8415ae0e57193c831e4f0b204352eb0945c45ced63c5a2029cde2878b0a8d26e282e5c129a7d78a6e2d271415ca63f8aae2c3d44e38965c585008102414820989073390de2938b094d39bc5c71608020fff3962832041c620fb7053b82bdc13ee0ff7048792b141aee0ab504a69e162958b0ae53c745cb161402040907ff9c31416820c890544832dc1bee0a0f058782ea492720a33079b831e4e5d170c5867682d8c1ffe7545078e822741cfa097d05be8244c1a260a97079782bfc175254450572899ac151a08792122810d4196a5639079f5d51608120b6307ff99114119a0ccd07178397c12fe) (ReplayFast.packedGroup 4 0xbed06a18267c1dfe57a5056c83b64adaa094d071f537561ffe51d504ff82c7c12be0fff050c9c754fc4a0fdeb8eac2b94b34951d5858299b5417de0adf2bd2827641f5e6255066b55b5615ca6970b36ac1024160a0b63206a839e412f2089f06cf95e9413b20baf046b82ea4b1aa041f055a836e4ec0a6cd909a65635615ca35df069e828cc10f244a5076250356169a5755057283d3c129e72152cd255d56f6aa57a504a6824faf6ab0b0504ec8253494a94b558b4e9b4846c760a0106769455462d60d6905b491f6473e60f4106ce826ac1eca0ebb043d83194162951558500833b462d647d904d583e6c1776087b058c82fa41bd20d9d07a08269436b94a55849f831bc1dae625585d4836e4c122263aae2ac33b416c60fff043e839f412fa0b7d068982a5c16be0bff057f90e541c6e0ba905b78dd9413560eab25ca828fc156a134d06b582aac1eb6128ca5cac2b945bbe0d3d043c9ca52872b497104a6828fabb2b0ced05b183ffcf1ca5495044e8327410fa0e7d04be82df412260d1304cb8283c16be0bff057f8353c1b527a9524b895414147d7a95871b821e41466629508b95ca566eca09ab3de058a5616de376504d583aac1f367bc139b292592a92b0b0507ff90254125e097f343282764149e327907dc9a8e2812b6f153f8ac373c1d5e7e98b78ac280408120fff258a82d0411120c89073b9e1941bed4b1587ff9905419fe0eff04ff8225c163e095f06af8393ca42a043704d4831e4c6d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56d505d4835dcd7b20ab502268363496a9513587ff968d414f20ce7043b8247c1a3e0f1f074f828cc151e0b4d2774568d6bb2a0a8d3f8a8280408126c3505208262413ce4378b61ac280408120fff201a82d0419120a89073b837dc141e0b0f04a697e9416ed403587ff9bf546fca097eb7eac3ffcafaa5bb906af55f56160a08ed07ff971549baa) (ReplayFast.packedGroup 1 0x26c8810041fe20b0507ff944d415020e31070483e9c116e0fb7053b82bdc13ee0ff7048795e9415b20ed904ec83adc18ae)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b12 : f 12 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b68 : f 68 = false) (b84 : f 84 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 44, 79, 90, 113, 120, 136, 169, 175, 176, 181, 193, 206, 249] := by
    by_contra hno
    have : (pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 24 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 136 ||| 2 ^ 169 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h24, h44, h79, h90, h113, h120, h136, h169, h175, h176, h181, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b12 b22 b39 b45 b56 b60 b68 b84 b87 b88 b90 b96 b103 b124


namespace Packed33Bank.L3Data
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

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L1Proof Packed33Bank.L2Proof) Packed33Bank.L3Proof))
