import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,false,true),(49,true,false),(45,true,false),(60,true,true),(48,false,true),(48,true,true),(31,true,true),(31,false,true),(47,true,true),(7,false,false),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(49,true,false),(45,true,false),(60,true,true),(48,false,true),(48,true,true),(31,true,true),(31,false,true),(47,true,true),(7,false,false),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 37935634358277) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 91818415939715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293049477))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 43432789794823))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 29139004465157))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 47830836371463) (leaf 84022336846697872777953286)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48932092846101))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 101715094462601))) (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 121506840682651) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124806583574659) (leaf 1351717))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 103915460010125))) (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 131404458746027) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 64324987412517) (leaf 64325255864341)) (.fork (leaf 33538661720085) (leaf 64325524299813)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (leaf 134702859460787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (leaf 1613893)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 136617030286625992707948676))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630687883271) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 110514274869385) (leaf 114912455614601))) (.fork (.fork (leaf 114912455598217) (leaf 128106595131529)) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928820162629))) (.fork (.fork (leaf 59928820162573) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))) (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 52232104501263)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (leaf 53331750412365)))))) (.fork (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 132505178579145) (leaf 140243660158007591654981776)) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327135043605))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704470319253) (leaf 134705007206597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (.fork (leaf 65427317907527) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (.fork (leaf 122609976631495) (leaf 122609976631447)) (.fork (leaf 118211661586583) (leaf 135804116164759)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568904) (.fork (leaf 1794139) (leaf 67626341195803))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 139103053717709))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))) (.fork (.fork (leaf 1843297) (leaf 53332690018337)) (.fork (leaf 53332689952801) (leaf 70925010280529)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15772442819))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 130307766132963)) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107217) (leaf 141303419363561)))) (.fork (.fork (leaf 132507191877809) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975162455) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332443))) (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768245) (leaf 141304224768221)) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 141304358985975) (leaf 141304358985951)) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4276489) (leaf 4243725))) (.fork (.fork (leaf 4210959) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (leaf 4227365))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4309295) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4260185) (leaf 4325721))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4260199))) (.fork (.fork (leaf 4276583) (leaf 4227433)) (.fork (leaf 4260201) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4506021) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (leaf 4456879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4424133) (leaf 4456903)) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4424145))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522453))) (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4538839))))) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (leaf 4407783))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4424181))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 14227767307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (.fork (leaf 14698020880) (leaf 9664552976)) (.fork (leaf 15771762704) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (.fork (leaf 12214255635) (leaf 1531923)) (.fork (leaf 1204283) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12214255651) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (leaf 1925283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 11275165736)) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036))) (.fork (.fork (leaf 117659287601196) (leaf 11543601196)) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12550832180))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 14698315828))) (.fork (.fork (leaf 12080472116) (leaf 131953475846196)) (.fork (leaf 12080537652) (leaf 16308928564)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715))) (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 15772254284))) (.fork (.fork (leaf 131955086458956) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (.fork (leaf 14698578004) (leaf 14227955796)) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 131955757547606) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (leaf 16107044971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38521847846))) (.fork (.fork (leaf 38924746820) (leaf 39193231434)) (.fork (leaf 39461732434) (leaf 39595999320))))) (.fork (.fork (.fork (leaf 40401535092) (.fork (leaf 5456447) (leaf 5538459))) (.fork (.fork (leaf 5620389) (leaf 46847615557)) (.fork (leaf 5800635) (leaf 48324190793)))) (.fork (.fork (leaf 5980881) (.fork (leaf 49800766029) (leaf 50606170703))) (.fork (.fork (leaf 6259443) (leaf 6341373)) (.fork (leaf 6423303) (leaf 6505233)))))) (.fork (.fork (.fork (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))) (.fork (.fork (leaf 2348900355) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 20341837570051)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 109411004637315) (leaf 40134926082057))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 111610833232003))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 112711552835717)) (.fork (leaf 81605370723245044590043146) (leaf 98416693764227)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 117108525670533))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 47832447049751) (leaf 100615985488007)) (.fork (leaf 122712686017380005652349062) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 6107127819) (leaf 12550643867)) (.fork (leaf 12550660251) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 34636696870935))) (.fork (.fork (leaf 52228882915343) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 125736550106432867944038544) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 125906229502117)) (.fork (leaf 100617059377319) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 26940786663433))) (.fork (.fork (leaf 26940786647049) (leaf 89464347826474012186542088)) (.fork (leaf 92919941079177) (leaf 101716168335497)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 131403384938639) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 33538661834789)) (.fork (leaf 29140480991253) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322458773))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195878797998850196)) (.fork (leaf 34638307680279) (leaf 30239992635415)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 35737953558553))) (.fork (.fork (leaf 35737953443865) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 67623924949019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 4362575921) (leaf 124808194449539))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 56630151012359)) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 119310502125765) (leaf 128106595147913))) (.fork (.fork (leaf 119311039013061) (leaf 119310502109321)) (.fork (leaf 119311039013001) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 100344827885064449117683724) (leaf 130306960629957))) (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232238784527) (leaf 100949364644900102929465358))) (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 52232641372183) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 135804116164807) (.fork (leaf 142057860602720521998090390) (leaf 53332287332377))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)) (.fork (leaf 139103053652125) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 70925010329689) (leaf 7181459523))) (.fork (.fork (leaf 7181459491) (leaf 16309330147)) (.fork (leaf 15369789603) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 136904835670185))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 141303419363565) (leaf 132507192107185)))) (.fork (.fork (leaf 132507057856689) (.fork (leaf 141303419347153) (leaf 132507057660081))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 136905775440055))) (.fork (.fork (leaf 136905775554777) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4260103) (leaf 4227337))) (.fork (.fork (leaf 4227341) (leaf 4260111)) (.fork (leaf 4325657) (leaf 4210983)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4292911) (leaf 4358453))) (.fork (.fork (leaf 4260159) (leaf 4342101)) (.fork (leaf 4309353) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4473225) (.fork (leaf 4505999) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4538783)) (.fork (leaf 4424097) (leaf 4489633)))) (.fork (.fork (leaf 4522401) (.fork (leaf 4440491) (leaf 4555181))) (.fork (.fork (leaf 4473269) (leaf 4522423)) (.fork (leaf 4522433) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4440523) (leaf 4538829))) (.fork (.fork (leaf 4473303) (leaf 4456921)) (.fork (leaf 4473305) (leaf 4473317)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4506097) (leaf 4440565))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (leaf 10200743947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (.fork (leaf 83572547584016) (leaf 10200743955)) (.fork (leaf 10201751576) (leaf 1335443)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 1532051))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 10201292824) (leaf 10201423896)) (.fork (leaf 15771828248) (leaf 131951596797976)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 1335403) (leaf 94569274638376))) (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 136350985551916) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (.fork (leaf 12080078900) (leaf 116560312827956)) (.fork (leaf 12080341044) (leaf 12214296630)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 12214689846)) (.fork (leaf 15772074038) (leaf 14227767355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 13691805772))) (.fork (.fork (leaf 1990851) (leaf 14698512460)) (.fork (leaf 13691084876) (leaf 13691150412)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (.fork (leaf 16643981419) (leaf 37850546188)) (.fork (leaf 37984780302) (leaf 38119047188))))) (.fork (.fork (.fork (leaf 39058980934) (.fork (leaf 39730249820) (leaf 40133034092))) (.fork (.fork (leaf 5046837) (leaf 5128759)) (.fork (leaf 42149421623) (leaf 5210739)))) (.fork (.fork (leaf 42820592185) (.fork (leaf 5227125) (leaf 42954826297))) (.fork (.fork (leaf 5292669) (leaf 5309055)) (.fork (leaf 5325441) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 5407371) (leaf 44834103871))) (.fork (.fork (leaf 44968337983) (leaf 5489301)) (.fork (leaf 45102572095) (leaf 5554845)))) (.fork (.fork (leaf 5571231) (.fork (leaf 5587617) (leaf 5636775))) (.fork (.fork (leaf 5653161) (leaf 5669547)) (.fork (leaf 46981849669) (leaf 5735091))))) (.fork (.fork (.fork (leaf 47116083781) (.fork (leaf 5751477) (leaf 47787254343))) (.fork (.fork (leaf 47921488455) (leaf 5915337)) (.fork (leaf 5931723) (leaf 5997267)))) (.fork (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583))) (.fork (.fork (leaf 6161127) (leaf 6177513)) (.fork (leaf 51277341265) (leaf 6431319))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 6 (by decide))⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 6 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩, ⟨⟨(sz.scPropC 8 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩, ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), (sz.scStep1C 2 (by decide))⟩, ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 3 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩, ⟨⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩, ⟨(sz.scIncC 6 3 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 7 3 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 8 3 (by decide))⟩, ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 3 (by decide))⟩, ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩, ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x62b022b4015a1f2c0f2d0b96c0e58365a0b2d01960e96834b70a960296864b41258025a1e2d838b058b40c5a1a2c0a2d0116f0e160616850b40858305a082d800b07f341f9a17cc07cd0de6e0bcc03cd0ee68373057340b9b0ce604e6807343d981d9be16cc06cd0d6682b300b34399b06660a66813343198119a00cdc3e981e9a174d03a60da682d36034c1d4d06a6855301537865302534029a1e4c0e4d0b26c0c98349a0a4d01260e26831370a260226861341098009a1f8d83e305e340f1a1b8c0b8df80e3076341b1a158c058d0cc6c1318031a1e8d07460b4681a370d46054680a343918191a148d812306234111a008c1f0de0f0c170d038686c302c34061b0e860686854340a18321a090dc02183c1a0e0d0b060306868360a0c020d0e06830301037c3018101a000d0ffa07fa85fd607f41bf505fa80fd077d41beb857d017d433ea09f401f50f7ac1de82dea06f50d7a057af017a0e7a833d429e809ea18f5823d003d43eea0f74177503bae1b740b7501ba875d035d42aeb02ba0cba825d402e83cebf839d059d40cea1a740a75013ac38e818ea1475023a0c3a821d7003a0fda83ed42f680f6a1bb582ed00ed43b6a0db415b502daf0cda04da806d43d681d6a16b581ad06ad4156a02b41cb5065ae14b404b50c5a822d002d43e6b079a0b9a81cd43668166be03341d35069a854d014d4326b049a009a878d41c682c6a0635c3468146a02350e1a061a850d604341835041a800d07f5783f505f540faa1bd40bd501eac3ba81baa15d502ea0cea8275700ea0f6a83b542da80daa1ad582b500b5439aa0cd414d5f81350635411aa00d41f5507aac2ea80eaa1b5505aa01aa8755706aa0aaa8155432a812aa01558795039542caa06541a55e0a5402550e2a83150515408ab0c2a042a801543f281f2a1795c0f28372a0b9501ca0eca83656159405950cca826500657c3d281d2a1695034a0d4a82a5602941c95064a852501254312b8225002543e2a0f141715038ac3628162a03150e8a068af0a8a028a864541228022a1e158385058540c2a1a140a15010ae1c140c15020a860502054002b0ff207f285f940fc837cbfc17c807ca1de506f20af28179619e409e500f287b903b942dcb81b906b9415ca02e41ce50672c29c809ca18e50472007287d9783d905d940eca1b640b6501b2c3ac81aca156502b20cb28259700b20f32839942cc80cca1a6582990099438ca0c641465f02320c328219400c83f4a0fa585e901e94374a0ba403a50ed2e0da415a502d2866902694034b0f52075285a940d48354bc1548054a1ca506520a528129618a408a5005287c903c942e4b81c906c94164a03241d250692c2a480a4a192504920092fc3c481c4a162503120d128289602241c250612850901094304b8209000943f8a0fc417c503e2c3788178a03c50ee206e2f0ae202e2867141388038a1ec583b105b140d8a1ac40ac50162e1cc40cc50a62813106314118b00620fa283d142e880e8be1b440b4501a28751035142a8b02a20ca28251402883c8a0e45c2c880c8a1a4505220122871160c4414450222861102117801107e141f0a178407850dc2c1708070a1d8506c20ac2816170cc204c2806143d081d0a168581a106a14150a02841c85fc1908290a04850c420442802161f040f050b8281c106c14160b80c1074141a0a150405050c82c1208020a1e0507020b0281817868102814040a1c040c050202c3008100a00050ffc07fc85fe703fc0dfc82fe407f03bf20df9857e017e433f209f801f9f0f7c077c85be40df035f20af980be073e419f214f804f90c7ce08f800f90fbc83de05de40ef30dbc05bc80de43af01af3c2af00af2197904bc00bc879e60e781679033c869e029e404f3871e031e428f204781879043cc00f03f720fb90bdc03dcfc3770177203b90edc06dc856e605b819b904dc806e07ae41d7385ae01ae435720ab802b90e5cc1970297204b90c5c045cf005c0f9c83ce42e700e721b3982ce00ce43a720d381539029ce19380939009c878e038e42c73031c0d1c828e404703873e0c381439021c860e020e400730fec07ec85f640fb037b20bd9c07b03bb20dd90aec02ec8676609d801d90f6c83b605b6781b606b6415b202d81cd9066cc29b009b218d9046c006c87d6707ac0bac81d6436b016b203598756035642ab205581959ff04ac00ac879641cb02cb2065986960296404b21c580c590a2ce04581859042c801607e641f330bcc03cc86e64173007321d99e0d98159902cc86660266403330f4c074c85a640d3035320a99c053039320c990a4c024c86266089800990f8c83c605c67c0e3036320b19018c0e8c83466151805190c8c8246004643c338386058640c321a180a19010cc3830183204190c0c040cf000c0ff483fa42fd00fd21be982fa00fa43bd20de815e902f4e19e809e900f487ba03ba42dd303740d7482ba405d039d3f06740a74813a431d011d200e987da03da42ed207681b6905b4e03681d6906b4855a015a432d304b400b4879a41cd02cd3c0cd034d20a6901340e34831a6146804690c34821a001a43f5383ea05ea40f521ba80ba901d4c3b501b5215a902d40cd4f826a006a43d520ea816a90354c3550155202a90e540654852a702540c54822a401503e520f2985ca01ca436520b280329e1d280d290a94814a064a4125300940f14838a42c500c521a29c145004521c2906140a14810a618280829001487f203f27f0be403e486f24179007921dc98372057240b9219c809c900e4e1ec80ec90b6481b206b24159301640e64833242990099218c9e08c800c90fa483d205d240e930da405a480d243a901a921549c0a903292094900a40f2483926164806490d24829200927c38901892144902240c248212600481f8907c485e201e24371382e200e243b120d88158902c4c3310131201890f440744f0b44034486a24151005121c898322052240912188808890044e1f080f090b8481c206c24161301840e84834242a100a13f0c840484804243c101c121609818206824141202081c090604e040818090404800207fc41fe30bf803f886fc417e007e3c3be01be215f102f80cf8827c601f01ef1077885bc01bc435e382bc00bc439e20cf014f10278c31e011e200f10fb807b8f85dc01dc436e20b7003710eb8c1ae02ae205710cb804b8805c70f380738859c40ce034e20a71809c071c418e214700471e18700871003887ec03ec42f6303d80dd882ec407603b620db1c2b600b6219b104d800d887ac60eb016b1035886ac02ac7f80ac072c4196214b004b10c58c116001621f3107980b9881cc70d98059880cc43a601a621531814c064c4126201301e310718f0b180318868c4146004621c31830c050c40862183008310018e1fd00fd10be881f406f4417a301e80ee8837442ba00ba3e19d009d100e887b403b442da303680d6882b4405a039a20cd1c29a009a218d10468006887d460f50175103a886d402d4780d4075441aa2155005510ca8c12a002a21e5107280b28819470d2805288094438a018a2145181140614410a200501f91f83e405e440f221b900b9101c8c3b201b22159102c80cc88264700c80f4883a442d200d221a9182a400a4439220c901491e049018910448802407c441e230b88038886c44162006221d11c1a202a2205110c880488804461e100e110b08818406847c142004221c110608020886046081000110ff083f805f840fc386f802f8407c21de00de10af0c0bc033c209e100f00f70f07700b7081b8435c015c202e187380338429c204e018e10470e00e01f6107b085d801d8436c305b001b0875841ac02ac3f81580658412c201601e610730c2cc00cc21a61053001308718706300a308118430c010c2006187e803e842f4207a01ba105d0f01d00ed0836842b400b4219a18268006843d420ea016a10350e1aa00aa10150872803284294302500c508228401403e43e0f201721039086c802c8406430e900690854840a4032420921c02403c420e210b100310868860a2002210e10830805087810806084104200201fc107e0c2f800f821bc105e001e08770706e00ae0817043380138201c187b003b042d8206c01ac1f82b000b0439820cc014c10260c3180118200c10fa007a085d0703a00da082d0406803a820d41855001504328209400141e1e400e410b20819006904148301200e2083104288008821841c108000821f8107c00bc081e061b800b8101c0876003607c2b000b02198104c000c087a060e801681034086a002a0405038720032042902048018810440c01003e020f010b800380f0d80058080c043a001a021501814006404120201001e010700e160006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28291ee44c4a62f0e148717804f8a63ffe162b055587b7429453a2985bd827ec69e132298fe48787244531f1d0f0e4f0a62aba1e1c9614cdac46853338905f4490a6128208e49c14c52543c39282984dd876ec11d616eb0a4387d6c476127c9861182df42d252bc98e4285b8a679308010532859d27b9315cd0e6a830042b9a3ac89ce4c7b943b0129c98b5d826ec43931d6b047585e1c290e24c89364c735475932f711564c57943b0132c98fea8590429c93cc98be885c02599308eb04dd4d3262bb20ae69264c300c4f0208029464c7af42dc61fd505ea87c0c17c214e493a4c226c3ae13b4985728735256931e1d051487602469308010f768532c39960c530b29826ac2a660a7304058722c10d609630a8487464186a16e30aa0873d429c9344984c98564c12c538498bb88556c2eb61d6b0e758726c11362d210504874c42ae13389860087f242f922d898f0e821a43b01258986008dac417d217a90414876027d130c010fb0875843b0126898bd182e8c7ea2394105fe48a2662821f629e44c30b466112c898fff8542c2c5616dd042a4a22613da15ed04b1482262d9215389f84c20f42bba1e1c9b84c30044102176114004ac263ed61d809984c2bac52023d098ab587dac3ad608eb0f438211c51c131098ffd8f5c47c1308eb0b4d8b4826c131e870ed14982618021c9b0b4d875ac11d60b1b0fb58d0263ae224098b6887602701309f104b1878cc16a617aa9ff8c582414112ff196f8855c476e209310e4d8ab043ad61e8714704b7c61636149b0eb585bac2f0e0b871470487c6180236b10550821a471c208d49d78c30c428f12af18a3a8579411aa34f10bc6825d269e317a30ab68c58271e315d91b5882fa410060a291cd84bdc629aa1cd5054a8e38276e317710ab8875c4126238c09eb8c30042ee20bfb0ffd8301c3ad608eb0b7582c6c2d360aeb0ab8875c439a216d11138c282412621d809638c5f8c170934718aad87c1c47613871860082fec180e1d6b0b7582c6c2ab60aeb0eb882fa467630ac10ec048ec61806080316d8cdac417d20b1d1cd8c79743c3929b1860082c6c2ab615710a508dac62bb21de89358c538c2b793ab18eb5823ac163616bb0b4d853545a421ca10ab84e2c629aa1cd504018300c2cba1d1d0f0e4dcc618021f070a43875ac11d6156b0e4d87c6c13762fd09298c300417f61ffb0603875ac11d616eb058d85aec2d360aeb17e84c8c61802178704238291c3ad608eb0b7582c6c2d761f6b04cd8bf4639aa1d8116908db4277a31d6b0f834af46175a20d112c085bb27ba30c010f438761c170e1d6b0e7585bac2ad615bb0a4d8a6026da316c10eb849b4618021f1b04dd8cb462ae21ca10a6a4f3463e0e14870eb5823ac17f617870ac38c48241a30bad0b5a4fd462ad61f6b0575875ac11d616eb0f438211c180e312096a8c55ac3ed60aeb0eb5823ac2dd61e8704238301c452136518f058542c18a60953041982b2c78a324510f764b14613e20a6d04b14914616e216490f24827c260a3098b04d585ad410da09629bc8c74c414112791860085dc43e0e14870eb5823ac2ad61c9b0f8d8e04273231eed05ea8fe04399521918629826aa7d23084904b64ba46149616530e6549a46180217710568853446f412291997085e8a79230c010bb885e1c108e0a470eb5823ac2dd60b1b0fb58266c70212711860085dc43d0e0b870eb585bac2ad61c9b0a4d8e04272230ba30ed182f0c3f863fe10f0e4b8461802177105fd87fec180e1d6b047585bac1636169b05758e0462ae21d710ec0874c472413fe18bd185c742b061f630bc3875ac163616bb0ab88313411a935e18eb585e1a4bc317310e4a855c47d0214d490f0c5bac2e6236809770c23143cda0c489370c2e8c3b46178313604cb8617461da305e187f0c3ec615830f0e4e38613ca1e1c9470c5e8c17461da30ec185e0c6ec32e410fb149d862f461d8305f182c3266c321210bd148d862ac217610ec04b5863ad61c9b16904958617461da30bc18d50262c31e0d0a868778c2b592e61862182c343d5a1fe3050485d14174922618f128f186148a09f09630c23542f1a1e0c9230c30042ee215710eb8874c439a216d11bd0c28243b02169b15d0c23ac3ed533a1860085dc42ada0b1b0b8d87c6c11361d6b0bb5823ac39d6156b04f582dec13f614870add87604100616d10af2851d411aa14950f0e85474163a0b0d04e0822242b593b218bc38ab043ad61d311e90c2c6c2ae12d218bb8855243a920a089c90c2344141129218af28235262433b410bd1484863e0e14870eb5823ac2f0e15871510c2e8c3b461d831ce04f0862f460bfb0ffd875ac11d61f070f438211c17fa0ba30ed18760c66813bc18bd187c1c290e1d6b047582fec2f0e158712a04e70617861f6294e0c55b414f61e870e3a8768c177a26c18fe18787275830bbd0f0e4ab062ee217870523875ac2dd60b1b04cd8a90271831cd105044a3062ee21f070a43875ac11d61c9b0f8d8a90276831da311a08cd062e261f6291a0c2e8c3b4615831aa0c29743c39254185d18e506628229418af187d8a62830ba30ed1854745c831dc30f0e4d906130a154d054982e9254830a090e68875c244831e4b04d582a34688317ad04b14910660821e4a9c20c594c149616f49820c314c299520418bde878727f0316530e454be063ad60b1a9bc0c5c4413e127818bd182ef43f7a330099c0c5ed4136923818fd6827c27b030c0319408200a6b03153105044960629960c5304c54a6063b021d710b60873527d03089b0e75856ea6d03149b0ab849a063f7a1f629d40c7e1411520c589940c5e8c2efa1f7d0f0e876f43ec52481858285b243a3128818bbe87872610314d91e8048206187a1ddd0f0e4bc062f460c03040185ef410fa33018f0e88c0616fa1f629e80c7e1411520b989a80c30042f921fc91c004a4062dd60c069880c5c0413e21e5304a9828ca6c0317a305c985e4c3ec52a01860082fa43bd217c90fe4876a4175238018f0e8a0063b023001860385bac15d5) (ReplayFast.packedGroup 6 0x1496925acc2d4716b1da51d908d802616b29350a4b8dcd45bd236a49b9ac5e8c17f61ffb1e10875ac11d61e8704238768c17460bc314a04a4d6746a0bfb0ffd8f8d63ad608eb058d85a6c4a513a35921a85aec2b761d6b0e758726c11362528921acdb14698a32c51bea894a416f62fd58bb585c6a6fab20d50bb885e8c698a252919aa8ec8416361f1b0eb5823ac3c3608fb04a3852ec39220a910e4a85cc42f121f89046a85534174a09e50f0e89f2414ba29650fb148356290e08eb0f8d894a26eab0c5313aac7b2c10393b558f8d8ad5611d6148699aac5dc4698a25291d9082c6c2e361f1b0eb585dac11d61deb0f0d85e6c3cb6163b059d879ec11f615fb0f0382c1c13f61d070a5d8f654392a1731046a85a8413ca1e1d0aae8bd947dca0a089ecac200418020b710bd18760439220b810af285b4411aa08150a4a8787412d220150fb18c8542c122895058885c4462012895840082dc46fca0c6d04f8830cc1466165304a9875cc3f961e530ae585c04103a14a90f3e8237475020c59042e8579c2f0a15430f98875e2642b177105048abc45dc12c1593e4855343af21c9504b44a056183a2014980ac24a42b7120158bd18558c3b7a2ac49bf2cb79468920aed0a658314c13161ecb10f24b7962b561dab0b298254c2b1615cb10f2ca2a42b693ee5860085e8c59ca1f6305be82d7417fa14a11b20871f259cb17a30ab68558c3b0a096d05d285534396214c497b2c5dc42f4608b10aa6876243f1208490f3685a84174a1f630f2e8a5962fc60bfc98b2c30043e0e14870eb5823ac2ad609bb14908760264cb163f0e668737a78cb16530ad54b1962f46312105fe821f445112865902082ff260cb0c010eb8855c411a237a58598876024f4b256104014ee965c4a158895d2c7a9c3e9a176691d2c27943d2a08d496d2c30043d0e0b870eb585bac2ad61c9b0a4d8b484715136a59e848b7c4414a28e10f43875ac393624a516908eca2494b0c010bb882e442f2209709052c30042ee217870523875ac2dd61e8704cd8768c174617830f0e8257411aa0a0d0eb8825c42f222d209712c22cc296616530aa9821cc16e622258bf482e62784b1f070a43875ac11d617870ac38a382604b1c9b04cd875ac2dd61e87052388a42778b1cd50a6a87254292a37310f0e87474180525c58a3a8a72457d129c5856f82d343fbd21c584d782d342b5d2ec585238a3826d8b1cd50a6a8279470512ac5847e82ff2658b1c9b13048f3163ad617311e904d31618022d210aa48752439360a9b0b4d875ac2ed608eb058d875ec3df60beb048d853ec3ed6097b0548889143b0217310e4a85a8412e208d50ffa82794648b3c2904a6489162da22af104b84b1163eb216d904ec85764134a15a50e9282a94168e27849bc2c79a416b927858a8b82b9c17ce2e8499c2c73ac3b0d23858f7c873e42ade358585a78961610861ed105d187ae4130e176b061d4ba16100233a90b868dda42d6237e91c888f864743215751d548ec8472321db5057e8751c29ce1d170f8b85f9c3dce16e7050b8525c3ece1de7048b8305c3b261ef9187c8f8163d8a1dc50eb68914410660c330519878cc18a6165304a982d4c13661c730ff98522c3ae6160b0ac5825ac3ca615cb0bd58a7e417c217010a5482c4451520c5894fcccbe47df2321904b14fbe612fa1513062c856d43a8614a90f8a4cbe610020b110b8087b243c3215990a748a3e611ba081c987cc200416e235b9058885c4464f23c5906298214c1066170104f887b2417c2088505768732c2d96165305a9829cc2fe61e190ecc8789264f308010ed6821b467b20ab50e5a852d45b72353906298214c60a217010f5e87b243faa1d190f4582d4c12e52db9975c82dc26b730b7119ac876b410da0c6d19ec89ae45d7308850a428e0224d7317a31a9c8314c2ae609ab04b18238c3d7a1f631d9c8579c75021f85045a878943faa3f810ef94ece63e6216230ab885a4c16361d6b04a34d4e618020b710bb8871cc2be61ff30a45878943f0a15e70f98855c416361d6b0f0d8726c2f36163b1bec85eac16a61e3304f8858247e3137d984b18f4643d7a1ec90e8c4cf6610020b710bf082f8413e208330619828cc3c660c530b298254c16a61ff30a4587eac3f961e530ae585eac2e0209630a54852143d7a28c90b7187cd4116a0b230f91821741039335985b88f16418a61ed3041987ccc2ae6098b04d58d16415da3e990bf085b2c13e20b53052285fcc3c493c598a6582bb258b30a4304094d16616e21ed3041987ccc2ae6098b04d582bb4399616cb0b2982d4c15a61533053985fcc7d321e2505228591413e236e904b14fa6610020b710e6282214290a09f104b18562412fa15b51d40858842c6138998442878925133165305394c2662ed61e4704094fc6614120c490e4882284392a1d79046a8788c71c13d1984368258c3d7a25198a72830d2723325e11ee48c46648c2211997c0855aa7c330c010bb8851d468322be89d0cc525c399a1616990cc7af43a320c350f6485392683325e10b5d856ec3ad61ceb0ab58726c113638109bf4c2e1c43c227109df4c53d42dc52be98a3a8735429aa16e51c144b7a62d7615bb0eb5873ac2f0e1d871148487a63ec60c4305568204a6dd315090f5e8746449021ec90ba848ba63d5a08129e74c244439112ce98bf0822143c4a15090b228294412c61ebd0f4185b8a6ed30c010bb882e442f221f910ef885fc42f46156d0eb882c6c2e36089b0a4d875ac2ed61ceb0b75823ec2bf60b7b04fd856ec170e3911049b873343eae36a91a78827943c3a14950b26825343e26096c99d4c30042ee23ea905c88535c169a1f4d0fab824dc5be21d709f54cc2a45d531f4d0f0b4daa628ea3b489354cc5043bf93aa9860085aec2b761d6b0e75855ac3936089b1c54cedc4681128a98f3e8207261531e1705a68525c2c2e37299e848b7c476533d2906004aca62a1215510b8048ca6178616929e94cbfc468112d2985f9878926a5323610600494a65a4239299db8891825253)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31090f0e828a460473cb50ec04808e2ab6175b1c24875ac39d61d490ab58726c11362e829ee1c55ac3ed60aeb0eb5823ac2dd61f0704238301c6c0228649b61c2f6c2c760bd90b3c4ab0e2eb638490e758752439a227489a61c73143e0a14791461c5d0c12c530c39884878724187089b0ab84fd0e3ad6155a97a1c2ff43b7a33a093a1c5a842eb217eb04758776a46871ebd0a42854625a871ff504a64d50e180216c10f60856e2528717a305d18768c170639c09721c5fe4494a3d829321c5f643d713a438ba785b242d1d32438bb885e8c3ec6092306218204c3d5a0a090e98859c417ea094c97c1c5aec2b761d6b0e75855ac3936089b1ec1cb4845d052d838ab587dac3ad608eb058d85a6c5a4215709f41c7df43ec52e83860085dc42ae21d710e9885cc4141208d10ec04b20e3eae1ccd049b4920e3d0e2d611bf44a20e103215589841c30042ee20b910fc8877c47451270384d58258a76070ae904ce823a266071dab1a2448c0e180a0be918908ce142eb525038aa88542272070c010a9082c842eb121038eb582fea7c0735e11b004b80e2d520a9d0fdc8728c107214e89901cd7843d0d22038eb585aea78070c5304d58d1226807090f0b6487b3a700734490f764a00e2f4617830ec18cc027ffb177115fe82c342e121d0905d24aff62ee20b090a4482e927bfb17a305d18768c4ac21d830b8987fec3ec63efd84758211a5dfb1ee7046c85b9a4dfb0be70a8b8d37255fb1e870ec3875ac39d6156b05fd8d9f249fb16030f018540c2a9e1e2f0ae785e3c3f0a1f79058287ee42a72237d8b798314c29e52d7d85b88794c12a60a330ed5827c412c617050622889f26cfb175b1614499f616e208330f998d43413e1227d84298794c18a609530af9876ac6db9287d8a3e82ff43e0e14870eb5823ac2ad60bfb05ad8b0a2677b0b1d0b9448ef6180217fb060385dac2dd615db05758f2f43b0121bd8ab68300c293a09e50e3a49af61836085b056d8784467b922bd96648521a797b0c0105ac822843ab124bd8f0d8276c29220b58985ec300417f60c070eb585bac16360aeb0ab8875c4166224089e9ec2704181a1c889a9ec26cc2b660c530b2985dcc39e63e3d8eec854e25c7b1e251b1ec314c2be5263d8f8287892747b1f4505ac4a8f62f861f62991ec254c3b65223d900a87872787b096310c88532a687b09750a86490f6474a1e1c9c1ec5df42ad1283d8e3e82df417f9203d845487e145bb92fdd85fe82df43c3a178305f28527267bb1499054c82c7416512ddd858285b2411d239dd84d9876cc18a6095304d582fcc6dbb34490f1249b7639e616530ad94ab763ffe17170fc982f9c59bb0b471a6ec8e745b4a3b5d169082c5c2d36099b047585bac3ff62ec49daec2c5c7ab92b5d85fd8e1c43ad629b09eaecf5c46e512d5d8a9e82b9a6abb17710ab8875c4166215310e688982414112e5d860082c6c11361d6b0e75855ac2eb636b105f48d1762f521fa915a44e176140a17f905e74c1766c020c02902ec23ac3ff53f9d8502820143e1d379d8bb885e8c3c0a15051ac24ce765f020bfa91cec5e8c3a062da505d14d67616e208530ba987b4c10661f330ab98262c3d9617cb0455826ac3cd627ed0e658594c2a660a730e4585cac10d62e1d04f8822142a12251d04b1821b42c8a097d0a89856d46a3b0b9d040e494763d7a1d19061a85b8c3c721cf50f414b87610020c6d05228d434603a09630a4287af43a320c350aa085c042c4237e4980ec25f42a2615b5062c872347e1927ed8f7688fb471da0bad057648fb616e20aed0636821b413e2096316dc87af459da15530b45830d411ea1f750a8485b8c2e660b530b354b3b616660a6b1df48542271db080105b88aab415da0c6d0436827c412c62db90f5e8d6b42e0214a91d3685b343b4216151426824842ca60a310ef98d9b611f21f850f124e9b6505a2bb517d68722c1516168b0b298254c2aa61df30f9582ccc14d6230c97d6c30d43faa1f35049087ac429ca150906058254c3a6535ad840087b243a321e7304b98554c16a60b330f458542412820c349556c200416e22acd052287314158a1f850b22827c43d860963057687af4679a0c350fea87cd4116a3fcd14168d8b414020c510620878c42a1215b10a998594c17a5362d840087ffc2e02382d040e8539410ba080b04ee8594c1455382d84d482072505b284d04e68594c3a953fcd84008565416ca081d0b80826a410b933cd840082a2c2d161e8b04a98554c16a616b30599829ac12e615090b71874643c723a4c9566c200416e2208d04f88221415da086d04b187af47b1a284d0b29877cc3a961e2504e68a9341516168b0f458254c2aa60b530b5982ccc14d609730a8485b8c3a320c391d26c79042b912a4d8400830d43faa0b65045a820742e0209a9062c4a13615a6153305398722c10d615090e8c830d42dc61d410f1c85d427b1b328d0a84854cc3a6617330b298254c16a61df30f95859ac3c4a16e3057c87a0a651b09b10628829443c4a1df30b2982acc14e615c90e8c4823618da0aec9f86c2ee43f3a09c29b86c556c15d625889d86c31b4148a3ba49986c538c1869230d967482214136215089a86c31b42b11250d8fd9855cc4449290d85b482f9c10020b711eda82764134a15a516ba82c442e221f670b738bbd4178a08251a24826ac3b5617ab06298254c16a6093304d9871cc3ca61e330b80827c43d920be10f0c854242b321f8104744bbd610020b7118da8f5c46d4a2c450a4b87bb43df214cb0e6582b2c18a6165304a98214c10661ecb0539876cc2e0209f105f08221465f12d7585b887d9c2d6231b51eb88da94588a34b50f768532c2dce1497062987be41066157305058262c13561e6b19ac8e6d412c60c6d0f5e8521413e217e111a44aed6100209a105d085c027b6b1f67115a4b6d63e6236b49adac588c168a2c149cdac21b42c8a3ef898dac5aec5ac23aa89f5ac21f42b0a0a989b5ac588c168a097905d282a1417b122b5925a8f2d62ad63e350fb54d2d63b26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c74945dc2814174530bb8bd1828144a813f3b9a94855ac3ed60aeb0eb5823ac2dd61f0704238301c6c023281141d8200c743209551ced4f8ee3ed62e3b9f7e8d8026c771e8704238301c48752a3b840082dc42f620bb10b288794464b5243b860289a22707714830ee44a0ee6a520a050ab587dac15d63bc10eb5823ac2dd61e8704238301c64352ddb8a8e878726bb7352905028b54273b7345b0f83875ac2ad635289f6dc23ec5db71d6b0f434db6e142e0bb5060b4eb6e13660c2b1d8182b7415d13cdb8f3687df4465134db8f658314c185538db85828246251b7208d04f84c36e4eaa0c53061582b725eb70c010fa085d042ada1ff9042182e8c130e176b061d82dec13f615b913b08856e161a16850ad64b96e11d21db90eec4996e16e21f510f048946264b717010ee8827c278b708010fa48f5aa68b717a30ab6823842ac235290ab582dac3ed614eb0575875ac2ed608eb0e7585bac1636153b0f9d875ec3df615070e4387a1c1236095b0aed853ec2a8e169b0a6d8211c2af60c0716908d804650208030eda8795444360975190d8d86c3ec61f45188d856b439a22bfd0a8685fe42a3a1e42988dc58343c1a151d0f688790a6c3717a305f18578c2c192a1b8f8285b8a64370a0513444886e2ee217a3147587d8c3e8a256b1735877e4140a36cb0e4e89f243b5a1e6d05048582429ce091705b88cbac2c921de70ea38745c2fce1f670f8b827c414663aeb84a98abae2b96081c9975c745c2fce1f170a4b8764c15da38eb9baa8532a51d717710bd1876f417c615e3043e87874161a08190e688b12c4b953d6b840085d2411d2153692b5c5dc42ff21ed105d2879c42d0a37909735c2e9464d6151d0bde8fff41709326b8f0e871f42e3225ca9635c5e8c157a1c9f0a3a8d4a46f5617fc9035c7d8c3c3a2fab902e8211a6f571f070eb5855aa77570b4115d5c79c43a421d8091d5c7b542e693dab860085e8c164215211c81855643efa08190ac287d8a5d570bf50b9a4daae12c21d809355c5e8c393617871690894a43ec61f1b0fa2823ac29760ba49455c5bac148d30ab944085e8c177a0bfd0fbe887a24e57169518d94ecae2ee216d11495874c414120c110b56872224a571d6b05fd8a722525709710b52859c242571df90f98825c25c5717a30e5e82af43dbe1f9f1b54851d413762b550bfe4d0ae2bca16d1046a873542ce22acb157885e342a1a1e0d0f568790a579717590eac8524410321d310bde89eca4b9717710eac82d642aba14910fc4874c42a9936cb9ee1855a4759708190eac4ab2e2ee216d10b3885e3469e2150d0f0687c7411123d3c9865c3004716a2ee3060085dc42f46156b0e4d85e1c3b022d211294857942da227910b8d87c6c11aa176b04758525416f614bb0f0e8bd0c3efa2e610fb14b12e2e8a0a089a25c5e8c2ada0b1b0a8387c1c74e609711294855c417fa1c7d0ffa82a6c2a9215630bb5853ec3bf6096d0b264a62e2f4616bb0f5d856ec5f061d6b0bb5873ac2d4a1ea50a9287c943bf2156b0f0d8726c2f361e5b046d8276c11f60bfb054385e1c128e09eb0f238226c4c161c950b988aecc112231b31770878743ec61dbd19214982e180217710ec0857942da216710e988524414123ff3040c8d34c102209c09ff9c5564707a24bc9bf9cdaa42d762f830eb587a9417f625c49ef9c20145f052df38b5d875ac17f617871b008a72263e70c010bb885e8c2ada09e50f0e85df416ba1759061187c8411221f6304b68282410fa164d0f5682ff42fea3099044349dce12c6086d05764adce1802310910f88c08a7ae7177d1d39875ac3bd61c9b0f0385e1c2d422d2105ae82244518229d29d39c5e8c16361f071294825c417fa0a9b04cd87fd410fa176b0b75853ec148e3e3304a649ece17fa3b550b384aece2ee216bb0add875ac39d61c9b044d8282439a2167098d9c29a42efa27429f59c5dc42f460bfb0bfd87fec3ad6176b04758306c1636085b056d85aec29f6169b0423859c411aa1cd104f287fd414121e110594859342d321e6d10e9494ce2fee14af1c19825845c65213385ae8f8ce18461f629719c3004164e1e5705b7876dc393e1e9f0bfb82f74147a0b611c004e0ce164e1e5705b7876dc393e1e9f0bfb82c7c17ba0805051e8c30a47a71fff059f8783c3a7a089e92e9c2ff42cb21c9894e9c308c63a70bfd10e9c21f43ec53ed384e0827ac2bd6176b047587aec3db608d50b4c85254408134d38bd1878a43c3a14950bbe8c59417fa087d058c87d8c497a1e6d13e44cd4e180217a30f7582c6c10b616bb053d875ec3df60a070f838721c2c8e2f131029876042da215e50f14859c411aa178d1c29c54343c1a1de30f214814e16d61f6b057585dac11d616eb0fcd85a6c108e0c0714c9857944b271e291c1482352532717710bd182ca4183a17bd0f8e8f70c14fa1f7d0fb18204c3d5a0a09135e874c412b20c490ed6856d44b020aec9789c30042f461fff1df18760416d61f6b057585dac11d616eb0aa38211c180e30130e4e85df417fa087d0fb18304c4f921dad05768532c18a6098b0a95855f42b6930138bd1878747b8617bd1731886f24fc70c430fb14ef8e2da215e504e0859c411aa08110bc68d3c24bc70c0118da8c424716a3bc514718bb8e3ad60b1b0ebd87bec4a5224610b4d8752411d61f6b04bd889143b0128e3860085e8c2ad61c9b0bc3876045a4225290af289e442e3608d50bb5852542c0e1e1d0f1485ef4293a0bfd1731c310c7d05366386008918c29921cc70a3b8ab0c17d13c638eb8855c439a237909231c30046f461d670eef87e3c4046292305f44de8e180217710bd18ac8c15c216e10f708319c138e1dc71e518aa8c2ab61d5b0eb585dac13b617870b6d8dc8a554736b105f482ea464513ca38bd182fec2ff61ffb0eb585dac11d60adb0aed8211c6e473eb50fb187df474792b2386008be0c404636b105f48c48c3dbe0b8f1491c5f246045312386008888c111e1e4f0be48c4243b0236c51a628c46244470c0105d48a804131e) (ReplayFast.packedGroup 6 0x9b30a55873a42d461ea30bce8784c3e06264f840e8258c2b9609530ed54893e13e61ecb040e8fb5c39d216a90e548251412261cec9fc7c55846e112f8f8a6589b9c1595278f8bf38fc3a771f368f0e768e63c2d46161304b18b6e45c7a09aa9cc7c52ac15560c5304a9893ec17e638989b47c2dc4299616cb062982d4c106617f31647ce26413e1348f85b8826243c8a3c3d0e764c23e5faa0c3a9047c7ef410253f0f9deb8fb5c3a8e2ad69387c258c128a14850f124cc3e2fda1fed0f33820dc2bda27e71bb382ba42d9223969087cdadc3e2e080105b88bfdc3d221d910f008b8dc395616ab0b298554c15660a4b05d982ba470761ef497fbc200416e22d770a808580429e22e370a55872ac155616ab06298594c12a6155304f985e2c3d9609ab05598292c17e60acb05d982ba439d2383b0e76820742d521ca90ee488ddc122617ad0f128cf2414721ef491bbc258c128a263c96bbcbcdc5cee0c531cbbc26cc29561ce90b5185e7447ad2e77842985e2c135622770f518fadc560d22778400872ac155616ab0b298254c2aa60a4b056582ecc39da0ae90e7488edc2e021ea91deb48ede10021e410aa085bd42bea16750f818d102636f09c91773820727d6f16a30ea188f5a6d6f14f7135bcf16c13661db305d98314c12a6155304d582b2c2d5616a30f5187c0c452d3f378f228899a5e6f08010fd282994183e0901171b872ac2d5616530aa982acc14960bb305748772429060af4971bc5a8c3d461f030a418c0dc3b920ae904d9876cc18a6095304d582b2c452d30378e5982acc18a6165304d58732c452d3bd791eb8dd54295533d78f0482d4247af16a30f5187c0c103a1ecb0ae58314c12a614cb194b4fb5e17663cd70aa987c0c2d561ea2956bc73a46bce179d17bd4f35e13660bb306298554c135616ab04b18750c2d453f57944c856ca5eaf1c9b1de889d5e2d36099b047585bac3ff60a47162b4b55e148e24c89aabc7ed43dd925578bb88726c6b023b4698abc7cc43f9a3b470ebc875ac3c760b1b0bb582dac1536352917214b15e410224c89a2bc236c13b63aca9c2bc7cc43f9a212b17c08ed1a7f2f156b0575875ac2dd61f070603882041805239793f382ba439d21ec9164b8314c299614ab1a6385a8c3d46081d0f818572c12a632978ed588a5e12c616130e764b25e10021fff042985c2c13161e4b0ba587b2c2a561701040e8788414420c210a548580c3c06090304318d31c2afa098d0e5582aac2ca6095304058292c15960af5140b82b5411ca33810faf4905e2ed60b6b0ec04a05e16e21eed0e7688e9c176a1f710b3649f9e13660bb306298554c3d9616ab1a63820726bcf31e704004979e1796170105a98754a63cf0ae90e7487b245dcf1ea90b804db9e173a1f949373c314c12a61ecb0ed982aac79cf081d1273873a269cf38a705654939e2f3a16a29c73c2dc43a5a1e3f0b9f8fd9e71d61cec97b3cd61c2995376790b38314c3ba614ab1a63820742b960bcb04a982d4c52cd39678fff8c36a52cf0a330ea98a8ea42cf0853041987b2c5476081d0fe98d31c16a61eaa9133c26ac3cd6151304b14d19e3b56170104a98794a50cf16e70e6c82b9a40cf1fff1d6d4fe9e17761fbb0eb5873ac3e0e0c47182e4ce9e168a1f6291d3c52ac39560c530b2985e2c15a60a4b156382d443de93ea78eb582eec3da936a79f448b0a24d4f1edf1635828b45c5532a785168585a454f0847047587dac6a5226d119184e29e12a60aab0f514c29e3f4217009053c2b34102d3f278a8b8d8025e4f2d21165d8a1f417d21d5b05ad8e71c2ed608eb0b6d852ec724f1c990f2c82e92624f153104bc4849e2ab60adb0f8382fa4393222c7165d830643ed608eb0a6d4b09e2f46156b0fb5875ac11d61f07042388c0417f92fc78a6d830626f8f1f070a43875ac11d6156b0e4d87c6c597639289ae3c2ab458b125c7901182fa2738f155b0ead875ac2ed608db0b6d83064393126c78a3e851d418052ac78481859d2658f168904f848b1e2ab60adb12e9827a2698f16030f0182a8a718f1e1d1463c2fec3ff61d6b047587c1c108e36010ffe4ed1e17b6163b0ebc82de42bf20bd896a3c5ed4142d354797dd8214a4a8f17710e4d8b12c628f0c010ab58236c13b636478ec08206479793a47846d8276c10320b589123c20043f6a337a9623c7d0429313447954383002488f0b890b494e11e11b609db14414c11e17b6163b05ec879e25f0f1cd90b648ec0a4f0f0a090ec287d8a570f154505d24ce1e2e0a1de10a844f61e299636fb1ac3c314c3d9525878eec824e2730f080104a087392630f17b5050a821527d0f1ce50fca4ba1e180209790abc85514550f0b2104b44ca1e110609629143c7ed47d753c878b42827442b71348794dd82aaa490f1eed0a6582b2c18a6095304d582aac6e0f16a30f518ec1e3a862b078f818258a660f157118328d6027a0f167d0a894b41e65920bd49a83c2eb43a2a0a8c9c83c2c6c2d36084705388d8043ec6153105a2828242d0a357a9903c2fec180e1d6b0b758dc32680f17a30e5e82af42ff9280790408e462600f156b0fb582bac3ad608eb0b7587c1c108e0c07178048fee40461de89efdc751c5bf71f6704008feec7df61fa504328e6ec17293efb8a7387bb46df708010a6582b2c18a6095304298542c76f52cfb8fff8284c2af924fb85b8820cc13562c50987dcfd0c2ad520fb85a282e927ef71e15042a4bdee2d4608530629852aa76f7081d0fae8cdee10aa0c550a8a82d942e01357b85fd87fec3ad608eb0f9d85a6c7cf72d2105d24b9ee10021d651cc887bb418ca16d50a658f1ee18a6170a963dc5e1c148e1d6b0b7582c6c13362d210f384feee3d962fbb8629896ea6f7714cb05658314c12a61ecb05558f6ee103a1f5d046185a8a4b7714cb0f764e6ee2a1629bb84a98c6ee15961eec90ddc23045eb53ebb85da8747a5d772edb0b1d4daee18021741046082c3255773aeb0ed54caee102e174d0f0b4f2ee2daa0bd4965dc300416c236aa925dc75ac14f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb90e3c85f628c430b7105828b0bc2d9209530574828cc17e60acb0ed5826cc2b6639dd3fe08314c2ca609f10f65873cc103a51410e765c08616e209090e4285c147dbd7fc185b88262439d96fc18bd182ef43f7a206aabe0c2dc43ffe16c90582880f4e9821f713ce08977c3d961dcb06298554c29e61e2b3160823cc137a14e31f1e5e70616e22c2f131798d0412a609b30ad98d4f42ce60c530b298538c3a3217730e79878244b0d7ac18bb88726c17b6163b050482f64624d62c184d9871cc2be608e9157f826643c4974c185b89a3044bbe2c2f13178254ce68168c185b887b2c2b960c5304a9857cc14662260afa0c80f42bcd6f419690829c29e8308eb0a6d82062ae83095b0f1d8d11c2cf17b419ac38977ab683262f05828e772968308850a845cd0614663c611cee58d0616e22c2f12578254c12c60a3305f985914591d6541840082ecc3a161ce9057487e742a821f94a8a0c5c143aa21e25059c8244c39062888a720c73744b9e2f8f37c0873a4908262410f549aa04103a35870ff958906100255810b808214c3aa60c5305a987fcc29560bcb0e7285a8c6dce081ca420c782c3a160c530aa987b2c2d5624e7040e5be0616e209b30ed982ecc4fce0c5304a98554c79ae174b05f985aac3f461ea316979760639c61e250e76826242cd95581b8c082ba4176627e70aa985e742d5616a2b8c0c20042a821f950fce820743d9609cb06298594c2956160b0b5182254291a3f66b540c200414021e211f4354a066aae1d651c208732af9033edb0ed157206100240810fd2821942dde1def060f82e543c16150b2440c314c12a609ab3040c2b2c700540818a7394402fe030c010bb8858b410861ed1198482e8c3d0e098705c3875ac2ed616eb0e4d879ec18760b7b0a4d8b4843ce215310f9882cc4141209750ec085a146a86150cb880c538c2d0551018f8b89dfac2035e0105b8504066aae2e911d7f5780610661e4b3300827c2ec030c1505d682a32cc030bd11cd751806104a09c505e28d12473ba09ab0ed58314c12a61e0b0ae59c002d803082d0f0b5300657be3dbeba00c2e8c121a09870bb582deaf0030b173400560062db21ee6b400c585c65fe0c16b800c977c39d208552000c7e7410393fff84d58e00a5fff08010a6582b2c18a60953042987b2c3b66150b12ef8315445fe0ae90aa085c0243ff2b7f185f8d2fc2996358718bf4ebfe3aca0af4957fc5b2471b532ff850289cfa45ff08010ed98542c39d21e21042a4e3fe3e0e14870eb5823ac2f0e15871bbfc20b44521277f8e8b8edfe5b7e0a1695bfc81fc4bbe317f1c018a9fc13560b6506298782c18a9317f8a6582b2c18a6095304298542c74ff2247040e4a9fe1002380304d5876ac18a6095304d98782c3ca637bf0b80481fe2b963fbb04a98cc0a6f7f0801042a854543c421ce904128f6fe7f76081c96dfcdafc697e380304d5876ac18a609530f058572c797d36bf8a6582b2c18a609530f658542c797f25df165fcc61c103934bf85b8874b429d938bf8a84827c2517f39dd05744c2fe16e21d2d0f1f853b45ece25de939fc58b45c7d3b3f8f168f8fc6a52156b0fb582bac3ad608eb0b7587a1c108e0c0711b74f8fe55de2cee971fcfabc6d3e08031aef89322547f1e2d17ef4c8fe3b2628f90f128b0fe6c7a1eca9a1fc28b46a521cd49c1fc94ac2d75283f85758a40479bd203f8a658e77c15952fdf9a948a87a6fbf08230ed18d76c49052bdf8a6e8fdea67bf369f1f578200c5e0235df99018f7f24bbf14dd040e4e77e18a60953042985f4c4dbd3edf8b41857d25dbf14a90b804db7e3c5a1496936fc20042f620bb10f288f32245bf3e8919af4f37e2ad61f6b0eb5823ac3e0e084712644c37e775e34710eb585e1c49921487047582d6c66bf36b114d782fa27abf0c010f838221c290e1d6b0bb5823ac2ad60c5b05ad8d4a46d620be91b538917c3c3a17290eae87b043ea9245f860085b9414523a1f0faa4817e68ba0c009fcfc2ed45f3f0bad0a764de7e18021f070a43875ac11d6156b05fd826ec39aa14d50b7287b943c3a0a950ec04fa7e5f063bc4974fc2d1c4d3d369f910f85e8a4d3f08e71a944ea7e18061f070a438f3443ad608eb146385e1c2b0e236e944fc7c741651309f8ebb853dc73ba3c5a978fc55ac15d63f970eb585bac3e0e1e8706038200c1746311f0ed14e47e10060c03188fc29745bb5211f856885ae27c3f0c011b5882fa410523a1f855087602543f17a313f78887e17f61ffb0eb5823ac3e0e1e8704238c07e10060c0305d18768c2bc6334093f7cd5bc3ad6178714f78561c3b0e08eb0e758521c2b7638b094f7c2e8c3b4631211b7788af4100536ef8e6a8f9bc29a93aef9fb78300255df0c0105fd87fec756225309677c30046ade1d6b0e4d85e1c5a42236f1fb7c761c170e3dd10e7585bac2b76149b196848dbe2f460ba31b378768a6adf16bb0f438735429aa0ba30ed18f9be2e3a095d0f0e4d9be3f060b831bb04e9be2d9220669537c7ffc2e2d326f8400873a415d20aa904e485c0248df0a051c37cb6bc55b9286f86008556c2d761de90e6a8535415422ac89dd7c55ac15d61d6b0b758301c68e12daf9e448d4a26b5f0bd105d8496be4d920c009cd7c7eb43d1929af8600820a418522d889f57cef04784a3cd1146349abe2d3a081c9d57c5e1c108e1d6b047587c1c3ff63ac10601492be13561dab06298254c136615cb1617873a42b8e1ca9040e4acbe3cb608fb04a38b8ba7a5f0c511e644b4be13660bb306298554c3d9616ab1097c5a8c7c5f1f43040e4b8be3cda14b11ada498be10020ae90e7487b24395214a915e74b0be3ca61db30ae588f3a705f08030ffe8247438f9202f840082ba439d21ec90b5482aa4579f25e7040e4cf3e3efa1d5891e7cd79c10393dcf842d820ec3a5215b892e7c843c661e26b7040082dc44f1e0b0104788be3c5a9e39770629827cc3d9609ab0f35820747dae1ce90bce85aa43b3a1ca90b5182aac12a60bf313878544c10da1d5696a7c893c18a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17710bd1855b4fbe20a090e68879c4cae21f310f5685ab4298a1c7d0e49871d43ff97df18ea29d7c4dbe308f90e7c8753aebe379f106278213cf2e2088ebcf8c279cbe8216e6b4f8c283c38ee1cef2f788253ac3e308430f689d8842b455ef18567873e4ade25b410ac755bc6180264510ec082ca43a421c990f38851f439a226bcb178c5dc42f4678f105d287d142e8a1f63050487ab439a26570bc78c30042ee217a304928f6ac3b0217410460879c496e209750a868783413461de315fe87d8c14121f7d122352dc62ee217a32818874c43e6208190504855a43b0a757199e787d8aaae31f312ba0595c618023bab0e445e5c6160a39dd10175a5c6a2e216171b9a8785aa2e31e1718128b48471fe7e313a9888a443d0e09870ac382e1c6fd21d6b0bb5823ac2dd608db05ed82eec11f60b0704a38286c3b360c5b0b6d830ec3a76147b05bd8581c3c8e14bb0b3d8526c18321ed53bd89ab442c2d77b18bb885e8c2ada16172728871d4d16252b1049297ac417fa280320d88bf743ec608fd0556876143f86165d1b5d828242c221d310b9a825343fea1e70a0d8c30043e821528af58c5e8cfc2217e30f1a82ef42c6a1cd10fb1878743ce21e0d05c689f22a56317710bd182e94f1621f630e498231417fa0a090f1a824d4f3c178b185568760c411d68b18bd1851f417fa773105d287264c8a21c9305948307411f977318bb885e8c2b0a09850fb1828241786149305be8bf743a621e1d0f8c822743c9a2eab0f385d4c62f0e1f870eb585dac3d0e170705d18768c723e1fc305e18a70455897e31ab1885e1c3ad61e8713708585aac6322910f438261c2b0e1d6b0bb5823ac3c3608db04ed82eec128e0c5b0a3d8581c3c8e14bb0b3d8585c2ada4e512818871d4103263d0a818c5dc42f4647d1049287d142e8a1f6305048760c10fa22e8a3e8c5dc42f460ba504c28561414123cdb0fb158f46180217a330e8853f4500630ab0bbe87df43c3a1f6305f287a14155a149d11d5853042a5161d18bd182ff4177a1fbd0f0e87d8c3f861f450b498e91c797a1e6d0a485ab461086256b0f689fc04124a2642a168c23e439f215e73f808279a99a3153d34689dd42a9a30c010ef482fa417521da915a45a346aea260d0a468c2e8c3b46155d1114583466d3e30251c7f8b48410063f5132a85dd4692a21cdeaba8d8d443ff60c07047585bac2d360aeb16908b2ec56b9635198128e3fc5a4265510ab58fd443ad629c105fe5954659762e831bf482c6c6bc2377ea4a8ccc2459762adca8a8c594c2b15615185d6830542dda25810f5a5b94678ca1ef2a728d3e442a2e0be72fc88279c6d3e2e3f16f88210c753e0ba30f43875ac39360c01156e8b4843da27f9115d55914618020b4116235e146392a1d80ac28d7f8440fe0a2512ef9414662fe1eecb028c7dcc15e63e3cbfc8c86ec18015f918fec8545cc7214f918ab582bac3ad616eb0f8387a1c180e27a4b5c8c20044bbe0ae918db873a2c7234a1119848239cdc227b1105b4873e43bce1d470fb38745c122e1f170bf38539c102e16e7143382c142d927a9112288ab7414661ea104a997882f5237111195d8cd8455ba1ea12f108254c28e6167305f9876ac18d634490f129fc442db258012be09d3042c8a17e104b19bf8429c62480bf88c300cf00216bd0e8c8abfc2fc274c10ff451c462fc274c0bd88c2b9c168e15d91b4f8fabc180608031efe87a1c130e1d870eb585dac39d61787062d85d6c597623031c788cef2e22361110f508b372c2236e1121088205afc232c710bd1578463b6a3802b708c2d1c6a5234dcbb08c26943ce156118bb885e8c3e5a14ad0b678210ce8014a1184ec8cf7ae42309d90b735484628ea0c16b108c5b541069421196a397202f8230a05151f57046390a2bc90eea85422e82358112a08c2ed4142d64118b75824ea882315cb055592042b02334871fdd9204651f21ea2b808c7dac5c763006b008c84644b5d401186008de842ee15fe18fda887fadfc314850f5e85b8aefc31da1185355f863ffe53e10f5185a8c3e0675e125f0c7b2c13567ce0a9f0c7ffc1556095305c582b2c8bc16de18ae58a3e4585d75e186298762c299645e1843a87bb2f3c31cd10e44567863da26f40b4f0c27a42e721678b8f0c7d043a5151e18419828cc3c660c5304a982d4c295615cb0bd585a8c3d467ae184419f382b5c31fbd37905ab863ad608eb0aad87dac59761de8a170d8d8461bd7ce184b18750c10396ce18fae8207299c314f90b7c824bc4b121dcea270c2aacbec209530f248b4a291c31f852cb0905841556245104a98b4a2bec30b710a5582aac18a60953041982fcc48a22260adb0c7d0c2d456b618bb885e8c152608490a6258d8617ba6d60a1b0c7ff418060c5d36b0c28f43c394d6185d98554c2d5616a3046189f9af2c31c9b0504565863d4616a304419c5862e8608c313275858612a615caa0b0c20cc14660c5304a9852ac2b967c60ab30c20043bce1d470fb38745c122e1f170bf38539c8f4162618e9785bbc48a17c618b51971861186081cb630c200416e21e910ac88265c3b2e16c9057489b74127148618b9e852f4d1421d8eb030c20043ebe08a70eaf8257c2ede17b70eab85abc8f4324510419828cc2c660c5304a98554c13661e530ae58977c39d2081d32a08bb9aab431f410adc596862cd21d78a2d0c2004bd4271a104b18554468cd71a1840093a842f5a15e11a338258abd437ca105b85ba86a5420b70a750c2dc42f5a1fad04b1826ac2f560c5305a9824cc3c6638bea950c20cc3e66158904f85f2862f5a1fad1c045b28613e21fad0e765d2863f261496aa50c200410a615730b80852a43f3168a18f678d00c55fe3f5705745828618320a090e6d873ac3d356f218f428d71a9e432c2f239082074ca821dc8a390c2004557609c917735ac863da21f930421858b42a1a1d7b05bd85dec3ef61d6b0bb5873ac2dd60bdb0b8d8261c2cb60a3b0f388568c3a5209b9053c85f62bc4315cb12ef8b0ba9c430b050f125d886174a) (ReplayFast.packedGroup 6 0xc5304a9830542e165819164458366bf321496a06cc54f4292d7f59840099164102e495905a487d24176e5599103f9fba47ad6080534ac85d74c6c2153d0f7b8e6ec18aa08550bdb87594182a1eed043b9c664c7916959a08c9116292b33b7f060b881fcecb26ce10bae8fe7439ce5599222c5d96640fe5050ab2cc921c47ad665985a185a8cf4b3080105b887ffc12c60b430f6e87454153a158d0ada8899c104216890b2287c42c8b36e19040b51166102e14e713bf8525c15ce79190f0b8e6ecb83252192fccd90a42c2d6f99840082dc439d2081d0f4e82a742d3a15b50ac6820842d12170104f887d94e04261c8aeccc7594172a0a15040e5d66610d236b0aaccc55b46c0224bb0bc35e6663f0a48e10f128b0fcd9c17199bf4c8dbec38ee0bcd043b5fa66163e0bcd0b8f5ba663ec61fbd0efe5da662dea0af50a4182d428d330a05358c5ea662f6a3ffead4cc2d0c12c56a998f5185a8c3e0628c2a94cc7c0cbd41629984298794c3aa60c5304a982d4c29561dab05e58a3e4f1331ea30b5187c0cf9c148998b2892d02e1336f190600542663dce16e70e8b8579c407a09e6b78cc535439aa1c951ce455c66145a36a8b38cc7be49d914719947c8973af6334d612d6456c6651f251e0b58cdf0443c5a2f1eb98cc2b94687d5319990390b82c63326c70f838521c3ad608eb05fd82d6c6d4d551985648817c3e5224fcbc8cc20b4d791591985e482a14424e1d6b0ab58726c5e4d41199efd82edafc331c910624578662a7a6428b70cc745c9c332a6f0aec8779c2fce46198a738edfc15cd5a199b2893002d433082d38e45286617d229af0ef45486640fe1d6530f4508662f461dcd151057066737631bb042a8254c3c2a2aeab20ccd9446a8e3fbb380c56066153a0ad524f4520667f766ce0b80cc200418aa08550bb285c042a2a081cb7f4c7ea43c394fe985b8820cc6f02267cb3f4dc784180147e98bd182fec3ff61d6b047587c1c108e2681060150fa610661e33062982d4c299617ab1a2485bb2cbd3155b10e482d6af3d30a8505e487262d3d35c810573527a6182a2bd0b8f4c5e842b421700b0f4c2e5483d31e9d040e5fba6136648810ed95bba612c6086d11335dba611064be0ab74c21b42a2566e98f5e8220c2dc57ae9840085c044cb64ae985e0876c2e5d31ebd0a4282462c5d308530f299f3a618a609530a65933a63b563802ba74c275c106e1e3704ab903a42cad58e98b779d5a2d1d317a70f3382d9c3a4e17272074c764c7bf57f698ba282244708d6f69860082a6c2d361e9b0bb5823ac39d615db0fb58736c6c8d73698ffd93d04477963698b0d82e6c79d17d698b218290c38f96d6985518d31c130575698e6b859dc3c7e173f0e5f8d2fc3e3e3d870bcf5c5a616e21cf104eb8b7ec12ad7e69a73485e1cd5c20846a734c5dc42f4676a904708b2ec12c20b610ab582dac3ed614eb0eb585dac11d61ceb060d8566c10b6155b0f9d829ec3af61f070b23878ec2e0e169b0fed855ec13d22d2126d4824942a8a0b450ea287d8c14121ead0e6887224fb5209112d708a0542e517da98ab69c04414221c74a6d4c2e94b35271a91a80822642b0a2c26acd4c5dc42d0a358134f05c6a617b217290b3c87c74113a1c710f9887ec4687976a98600877a42ab61d5b05ad85d6c3ad6176b0475873ac2ad61c9b0f3d82fec13d61d9b05bd852ec2cf61487044d8b4846aba0a2d05e6825d4ce520ba534949e8a43c3a0c2905148de946d856729860085dc42f46156d049282d143a8a1f63050487ab439a26f410e4482cc43b020c110e60874342bc61c7521b05a4a6174a7a290f0e904a4b3c236c2a094c30042ee215310598821c414121d810f8485f9413817a298bb885e8c845236c31823854c414462786a114c5e8c3d0a16850fb18288c4aad74298ee9922042fa564298b169e72288531e15042a85a741519682985d895b242f61702984e887222a05308170a6685d34159a6dc90fc98d8042c7e0bdf04238e2d411d61f6b165d5af26ae924bc9b06494d24294a48c8b1e4c301c62127dc98b7582bac59756dc9aae48737cd1a20bdeaae4de724292d65c98f30828042cc179c9aba48ab72b393310910118f2d4585171c9b06494d22a393162d156e587263bc22502a0e4c7d0c6a0d7ec985a68fe7abd930b4d1fcf8f2ea9d9328f91e735db262fc24b40ab64c200416e235af1e97827c2b5931ce929c48c9ba9593082d17415cb266af654c9147085e1c148e1d6b0b7587cec13363e7aaa64c7a1c2b0e1d6b04758726c29763e7aa464c2c945a42357b1812583261636149b0eb585bac17f6178705c388a42ae932cbb0ab587dac15d61d6b047585bac3e0e363aa9a4cdfa42ae2173117088f24445216d49860085d043e821e710b5c87cc42fb179498a6685d34168e4e48a4a4c208c3e620978a8a4cdcd44dc22add0ec3873ac103614e0a724c245cac9176498a9e92542ac934cd134b885d74107a15dd0f0e82fec2ff61ffb04038301c3ad6176b0475873ac2dd60b1b0acd8216c15b6083b0f9d829ec3af615070f8387a1c2c8e095b0aed85cec29f615470b4d8536c108e1fdb0abd82bacbb121616a9c4c754c2d520b5305e582072bb1317710bd18b484621262f1060c988243a0a0925214482f649d1228670ac2826143ec60a0937048785a9d130ae7254498a2438ee1737184f955c43f0a08b6a544c73e4dbe25571056758a26da127888a144c300410861ed112b5879c412ea1d210a86823043b01788985ec9fc242d1e164f0e7785d3caae2203d0fe75fc26f6120acf04278523caae2262f0ea787e1473b97b098f739e824138a1f8505229f4242b1e55710e475f4262d9279c13a605b4262ee217a3054285614130a0bd90fb182824dc121cef04a782b3cf4121f850617854c4ae816e0985e1879b43a6215a30f38820343c997a098400889f473ba0ae90e74827245dbd620985d285e14c3e256f114339a7c415ce70092ff885a3c7486174f0582873e4517d7009840087d24166e1f370e7c8b772bfe3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1754a50acfb4c13820bfb0eb587baa842b2d4728805f0564dc22fab210c5b0565d761da2a60ac2eb439d974158bd18276c2f0e7570a20ac22a42e223b0cac0ac210c3ff20ba2a40aca86c12c5701585b8831b410da3808a00ac20043dda31bb0a658732c12a60c530b2987d4c2da60c0b0fc58552c3e56170b0a998722c14ea49e51f1782a8cdad214e3040e9eba48392178106209884293cb41e51f1798402a3cb1ecb20f49db9283cb08010528876c4670e0bc105305db962f160a75112059b96174a17a30adc85ae4148633a70bec5cb963fba1e3d0f0e58b96187a09fd0e7e85bf43bba38c6a672cd8042f0e08470eb5823ac2ab61ffb19af5a3963ffe506537b287dac11d6084738328d8042e2d6f65860085dc42f46352918848cb143ae23b21058d85c6c3ad6176b05ed858ec11f61d9b061d82dece0ca17252932919943ec60b130e899a994149a17310e9887cc43b020a090bec85ae43d7214c10efa9c0a28ccb17a30f718278c16196a658bd182c4c3a26154ca932c30042f4609e50af2878743b021731243285f643d720a430bfa87d8c1626164ca432c788ccb417065bed28a9baa0cb149527d28d4a462121d71184797c929f4b156b05758f2d43ad616eb0b2a82c6c3af60c070f38878742f1a16430a865f696bd4a4c2521128d4a42ac217610ab58fe5c6e121d6b141f9c0442d7615073eb482d5413ca3dceaf52c3004d64a31091e5a875c4636a3b21104082c6c2e361f1b046a875ac2ed608eb0af282f6c11f615fb061d852ec3b020ba50b9885dc42f46156d239287d8c148676211f4885532be4b0c010a4a872543c3a1d810b218c0528e4b17a305498224c2a996b258bd18d4a42ac208e10eaa879542ad60b6b0fb5853ac15d61d6b0bb5823ac39d616eb058d820ec3e76095b048385a6c108e1fdb0603879c44ad61f310bec87ae4148616430fb1878743e8a1c9304498de12844b31091e5a8c6d441023dc8a612c23846f8e63c90e9e8f2d4636a340712d75a0962f6a175ea412c2924164a15490ea48b4846af61c9b054d85a6c3d36099b0eb585dac11d61ceb0b7582c6c107615070f838246c12b615db0a7d8241c2a8e1f6b0bed8736c148e7ac504b887a846a522cbb2aa28779c3a2e1f170bf38539c292e0ae7040b82b3476fd7ac58b9887cc4802217d90b5c87ae4159209290b14820a414862867058b85e8c3c3a08190fb18308c868a1fff0b8b8525c2bce0ae705be89f243b2608f90ed6821344b961e690f7382d7411520aed0bae82b2c647a14e8a1a2c7ffc3b6a171705be8e0bc4eae5545850b85ed4102d45458600879c43ae217313f22875ac3fd6083b2ad085382fc8b0c010ab582f6c3b0208c136a4830ec1476176b0b758261c3ef615a30fc685432c48b0b251690953243936169b0eb5823ac107617db2ec25111618020c5b0b6d82a64393214c10594541163ce21cd13d60875ac3fd61e8727c2c30043e6208231aae879c42b4616d10406853842e420b2104a6875e4c8221cfaaec2c7b44108615a30f5c8208c2fb1658585029e5228b0b0b1b3064875ac17f63f08a4c2c30042ee21cd10b68828243a8a0ba50f9d852ec3ad608eb0ab58db0c3e361d810590894a2950b1c9b0b4d8266c3ad608eb0b7587c1c3ff62d56a642c3004394a1da51b008e2d42f0e0847163d875ac11d61731058d820ec3ed617db36a4876029e0b080104e282f14689239dd113e826ac3b560bab06298254c2aa61cb30f058572cbc426b9112ef82ba439d24f210bb6964163b921541200085e52e20b0b710fc28c20411521e250b828cb1c69854e058e668973aec0b08cd3414558162ca276c8b302c76d440fe51b904ea98ba4690e7ee93e02826543fce49d8be02c205c39ce14e70ff39d016142e1eed0a658732c15960c530b298254c29a6083304c585e2c3c9609ab0a99873cc2c565eb9338c82b9c2bb21d3d047082014a6f215752b2c917e43f9a1e1736fcc2eb4f4b21f032e7c557e6186a0a4105a8517e6c0727af932dc82fa43bd27cf904f38cd7c185208290ab5878743ad61d5d0e5d85aec3fca08d4bd7cc2144e1f21d6b0ab58726c5a426cf904f39f3e629065cf9935782a8ad9f30c010bb88cd7c29a20ad10bad828243b021ceb04988830ae1f30c010aad872ec2d760be90ef482b2415825b7904f3830a43c3a1fe52fdc56de629060b39055187c1497c1537986008585c14ea0a2d31e48c6d4a77209e7263c821442da21cd1233c875ac2ab621f115b98760480221e1716c182eb42ba215310f468530c2bcd467984008300416e217710ab58726c3b020a090ae082a242e02338704f8531e6180265b905f4877a443e26fb90eb5855ac3cb654d1102f876043ad21ec12fdcc757411a96fb9858d875ec3df61d711690875242a92169b2008823ac12f62244a9dcc7b44cb72335f0ab587dac3ad608eb058d85a6ce37165b98aad85d6c3ad61ceb0e4d8226ce3732d210eb8546e63fce7eb904ca92762fd735211040b57ae6917215d905738305c100262e93f748285cb00272110f76898bc29960acb06298254c2c5645d9047487b24103a17010f3e82c44a94216191ace522e6182e62e93f748739cbe72093d0a4b57ce6142e14970f7687e4c140a1e2d0a658732c2d960c530b2982d4c29a6083304c58792c2a660a4b0b9585fccd3b259d90f0b82eb4e7b20ae704709ff6417d236b1301c970e43c3a0ba90fd4855743dce15e70ed187e143d0e2afd0f12875ac2dce0b050ab58cd7c13cd5c39860087c741452089d145d87a1c3b0e1d6b0e75855ac2b761d81055082352c0731ffb1f048ad72ffb3155b05ad85d6c3ad608eb0e7582fec2f0e14870ec38c48461760bfcb9ecc2dc4df32081d0e8a876742f3a1ca90f54856d42b1a16890f88517663ffe099d056e567666bb64bc8b4ecce1bc2c2d49d9bfac8275429ce207f040b9b86476fe0ae7040294b64d9c20a17236ccb2fcf5b31e0b0a859ab6618a6095305659ea62a5b340d90e739d284c1b20a170a4b87bb4c83279190a6582b2c3c2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x283eb456c78946d1e14850b888d434603a0962bf96c28143f2615173b9653cb63da25610bb96c2d1c17ce472cb396c208cd719472da9968205af65b1fd10ac456cb617f6178711b752cb6163e0b4d0b8f54cb6127a1e2d058b9b4b42c6e512cb696c239ce4594d2d858d8526c3ad616eb05fd85e1c170e236eb496c23ac3dbe15872c0a544b6180217710bd18740c3b9e28bb0f4382e1c3ad616eb0ab58726c29363529169092732e45b422d2216970b413cd422dacec82694dbe95c2dabe68ecfcdbea66050f0b82d34d3b1442d9a24826ac18a614cb28168ecfc13cd502dbf5c8285c3c2e7ec934ec57f36180e7dcd27e6c5bac15d63528abe6c2c94294a09a516908d5eca992099b31e68a2ac46dd63cd8bee858f43c397dcd860085dc417f61ffb0603875ac11d616eb058d85a6c15d649cd8ab8875c429a20ad11138507363ffe1fd90e7c82c142d925f8d0bae8b0bc15d2095304d9856cc2f6639dd0a39859cc11960acb0ed58314c2ca60b5304e287b2c39e6080b0b9582c2c9c9a17bf0b3387f5c11ee0a6f040f82cfc3d7e1fbf05029f934153e1e2d0bee858f43c3a0bfb0ffd8301c3ad608eb0b7582c6c2d360aeb16908d4a462121d71384a8277c10a2162f059c8311439060962bf26c7ffce71a6825332653936f09a738d16a39993616e21eed0ba685334a89a0aed0489826242cda09630a7182ce4103a3987050a85e52a89b558d0f5e82a0c6a79784da426827dc127a1db6a426c205c127a091f055f85d9c2ade6f94afc6c545c17ce578ca7c6c26bc299a4210abc6c7ffc2e2e0b170ff38739cbb196b8db60a92522971b2d470b765ce3655fe24810ff487a648e2257c0aec6d8a343b6a089722c68525aab1b203d0622990328b1b1f9305028239cd51a09951dbf853343a9a658504d2874942db232bb0b0b82d1ca1324585041187cc4a0896a8da6868205c28ea0b473dfa58a36112e08e705a392c345a8e4d0d358685694154a16d92c008205c292e5099101e878b46fbe69d90f0b82d348c42540d04d98e7746a7a0c530b228720c4e056b0db6868205a961b0a173286826549a1a6d0d0ad28db7cf4196d0da3068525a9a1b344904d58314c74dd650da0868205c5b7e1d4d0a668525c2c2e1f93050293942821b15a505528205c292e46190ea685334bf221616a306c7e4c8d317a0dbc0682864b01a0aa50b6c8525cd3b2157526fa8c6ec12a61db31617950365f0e3966b206c7fa4e5d20962bc06dc844b01b46990a4b5a03616e209b31cee8314c2e0a08331bc089432bfeb170504f85bfd63d4a1da511538d802afeb1db50a3a8239cf7eb7af50ad282a9413b216d9058b998143a9a660522fa937d2dbeb35db350c537d6a1323a190b0b8df7ca2a945f5850b9fae4e42258010582880f483ea41550a4b507d6dbc27135191f8254c3e4616450ed5831acdfc20962bd7ac200418020b17050b9fae4cc0a1d4d3caa8548c3e9a1ccd1d0c8785c996a16a50f52854943e4a1df90af398c5451f21f230f658272c2b960bcb06298594c12a60b530499826cc29e615f30ff98522c29961e2b0fd5875cc3de60a330a39876ac3aa646b50b7385fa4e20a1ee724da8a62cbb6a0ac904e485c0429ca15c1323a876042ad61f6b0575875ac11d616eb053d8281c3e0e084706038c04c2efa0bfd3ada85af418264814b23ac5e8c3ffe15e50b6882354942a149504f094ed43ad61e1b0f2d8236c13b60bfb0bc3855a43c3a2bcb0fbe87d8c186a08e30ade54ed63dd60b1b0ebd87bec77c55db5840082dc49eaa08e8badac5e8c2ad61f6b0eb5823ac3e0e084718e9526d66a52156b0fb582bac3ad608eb0b75829ec140e1f0704238301ce56946b5858285b24a0aa323f0edc823a2e56b0a190bf497d54e20a08e90f7382b2495a94cb5bc5a8d804716a084715d08d4a2f16b5635318a946543e6271350b7390cd46a52156b05b587dac29d61d6b0bb5823ac39d60b1b0f9d878ec2d3608470fed8b484c5a9433598da8c424ecaa25e30aa28725418d208d51b61827943ad669358f0e85df468957135858285b24585e0ae904a98d4f415961dab044189dcaac6b28f9046e87c8c3d9609cb0ae58772c17960c530b298254c2aa60b530499826cc29e615f30a6587acc3ae61ef30519851cc3b5608f30ea99df54160a16c9282a8b96c3c4977d5840085b9c2fd27cd50564827242e0215c12eea8c6d4621230cb148687b9abbab35290ab582dac3ed614eb0575875ac2ed608eb0e7585bac16361f3b053d8281c3e0e1e3b0b4d8211c3fb60c07169098b542bce71050f7392b566026177d1f9d82ff2c5ab17a30f989f952f9ab08e90f9491d546a52156b0fb5875ac11d60b1b0b4d8b484beaa1dd90af3874e43e6208510f3857d5610020b7127aac2aa42e0228db33aac2544670d47558bd18c6d462124d55045487b9c4bc61c950b988235413ca3d730f0e535562bce76550f4c8978c2b8215a8bcaac525c3f260a0534ec96764a2ab0b4d0f0b58556140a59d8a0aac7e4c48dd7e5596da879c43ec6158524c25d9562f4631b51c5a8c424698a355d1d9082c6c2e361f1b0eb585dac11d608db05ed858ec160e14bb0a43830645b6a1f630ac2821f4502a4444a82ac2c1441116055b8088d4a4621231b512d75be562eba0c3d049e9ee54292e4e0519535ee56112e0c010bb885e8ce32a0b910bc887e4417ae093710409381417f61f570eb582c6c3af61c8714958555470a57195858b98652a32b0bb53e8a5865641020bfb0ffd8301c3ad608eb0b7582c6c2b3616bb0b4d82bacb12a16030f01821fc39462d211a949c254295616ab0f178314c2aa6085305d98c9bab12b60950a4b938142c2d70958bb8877e4660d60958aba8b4846a5231090f92877e4fc2a5e150b8698c542a5e5ac905d99fba42aa60b4b04e658c562bce0a173e8ad6b2413661db305d98314c12a615530f65826ac159616ab248ac207415da08c304368ca1c39457e15ab0a97856292e15e70f0b87d34f63156159b6d9985628ea0c0105728ecacf0a2) (ReplayFast.packedGroup 6 0xbfb05c392342ab077fd91b5882fa4168e59838600980e491a21e8705c3875ac2dd6156b0e4d8526c5a421d7135fe855c2cd076e030f509240c3a8e17e70ef38205c3a2e4282b141c305441a14283b1748539cb9077f0305735b20e10020b710fc085e042bea0c350a719c40412c6081d33aa859f439863f3704f85fc0eefc20800af81c2004c60617010fc087d942f0215f5061a8538c12c6081d0b3e874542b696303840082f04162a17c10ac6856d42b3a2cfb050985b0c3f0a08f9345689432920714cd05a6852bc3cae0b27044f92f242e3d6e03b50185334295e1e57044f8527c115e1d272c7e5a80e3bce69e9040b5c80e3b462c650aa18521c2b1a08eb0ae887c6c2ae17403858d87a1c2ae21da30ae88550c2b1a48038e8a82072e007156b1fa88f70ceb6a1d6b0ee18d822dffb0bad060a910a4591157fd8fff99ff615ce47fd8aec85c5af7fb0c05057356ff6621253b8b5fec528467614bfd85f4877a4a7fb0c2937f458ff62f460b550b5d826ec2b761d6b0475873ac2f0e14870ec38c07ab3fb1e2d150f5a7f613ce53190af35c7f616d251fd8b589073470ba1ce70a4b8225c54de1f932bde9f5f43fce4b7d041e8545c162e3f0905fd87fec180e1d6b047585bac1636085b041d87a1c2d360aeb347e563f63a9a473cb47ec2f9ca1fa6a3d040b543f63a9a08e705a38b4846576081704f392b24299a6d5d33f48585c11f279dd0af352df62a2e0be7058b963743a9a5cdcbebec2654127a1e2d33d682094158a08f9263e87f9c2a2e080105b882f9cd8fa1db53f5c82c5c11ce0b47050b85f8417c262e90f76908b42e0214cb0f0b8314c175a08330f99827c43a227b2cb63ec2c5cb5b94c7da83e921f4a8fb1fe7058b8239c168e69d921169455290fb1771235e85e8aa0fb17710bd187814120a150511c285f3cce5a21c4abded28f43b6a52bd04ca824f43c5a67ad04128571417ce1fe704008545c162e08e705a39fae4142e69d921168785c169a31bb05d68feecc5d21eed04a990fa429961ccb04158314c2ca66b3ca35ec22b4295a16cf051793cb4d1ba29c4a95ed78f4f97a0be72f9e5f2f62ee217a30f96852b42a7e16cf044f8edfc299a1d4d056f87b4410864f2d04868fc2442061d7aaf9edecf4162e5b3d2e6e857f411ce473db2c28205af67b1d4d2d9ecedfc102d6b3d8fd9826ac2a660a73249e87fa43c3223430f6485da43ed20963040e85c042cfa17150e6182172927b080105b88d6742e220b111594827c2bc7b1527052b87cbc2bde1f4f05b78edfc3a9a14cd20ee5a8f65a8e4080a51ec2f9c162e56dd0bae824f42bba083d0ff38787417f617fb0ffd875ac2ed608eb058d87a1c12b61e3b0b4d8545c11ce6ddd05a38b48413ce08173ee69b574104a08f921ae8579c3c2e08230f988568c5d0e08b90f385b7763a9a082d040b8785c5a8e460121ae5e7763da208430f388568c14f209b8a8eec7b44108615b8a0eec5d3429de7bed057785294134a6244ab6ed13743fce72dd0a8b96b7613ce08e705a38ecfae5bb58dd2e6e85b3c9e5a426d044f57376102e6d5d0a668239c168e42d10b0b513763a9a1e2d2c6ed0854102d68dd841187cc4f9021e4ca86ec2694950a2d20a06ed872413e17f5d8bd1855ac3ed61d6b047587c1c108e6e98a3aec76945eae2d20adaec82047f1e7dcca5aec5dc42ba215311ff893fa286bb174d16a397062babb1ed126425b5769e0a5e2104a9828cc17e60acb0ed587ffc84ba725d0b8b87e4c123e0abf0bb382f3c2ade1dbf049b851fcc7da43ed05ef85d343da24c850b1f5c9763ffe08f70fc9827da84bb689d0e739317417ce679ca62ec5dc42f461fff0f96852b42bde153f059f852fc157e16cf31f68fc2415be0bfb042187b443ad61d7b048659e7611ce09e70ff38225c168e0b170fff85c5cc7da619d04d282294292e16171f84820f43da2084305fd9f7343ad6085b041d99fa42b71619da74e82c94294a357b1f848525a9d3b14971f8482fec3ff6080706039f7343ad608eb0e7585bac1636083b0f9d875ec3d0e169b0fed855ec15d6161730f8824948511689d8a4b919b413ce7f1d2796909b484217f1d85b885e8cec3a1785049287494164a1e253ff682214290a09f104b1829b49a3a0b03210889614299a1ddea68ec3004c23a591d0e6489614a23a1476ac8ec7ffc2e2e47ed3df694476299a4b8cb08ec30042ee209810ac082e442f22621cbb0ec30042ee27a6d210e826042b020b910bc882f5c2c6e621da696879c2843b17a33ef6947b4ffda6fed0e81908445176174d0a6682e1c147e1ddf0b75874c43da2149b0f385ffb62f461fff36765bfb63ffe1ce70b8b98fb4f7da47edbca490842f7db0c010b328259429020a1d3590853bac7db14cd21f6cb51c3dd97ded84528225c168e0b170e7387f9c84224d2d0a668caec2c2e49ed842187b448a8951ed8bb885e8c8dda1d030eb38a2ec3d0e54c90eb585a14f2c146ed860090bb429921cc90e6385ddc150274ad3dd650bb62f461fff2c769b3b6397a0abd0f5f9084417fa14cd34968521ab1db0c010fff9a5b4174a1e850b4296db43d0216670440872048422174d0a6687a9ca2920aa6adb6c30042ee20a090e4d85a6c13361d6b047585bac3d0e1ffb052382e8c46de1f390e5c85a04f759696d8f9d852ec3ad608eb0bc38561c528658152d9682bbc29de0b4d16a3968628cdb379d27c65e9b6294a09a50aa48752411ce151705f39f1b284db14cd056f5f1b62f46746d0e818759cc959746d858b82d1c2ee217a3050495324e95a357b04cd8768c174616eb0fc18291c3ec61dc30e7387f9c3c3967ad95378739c89597bad8bd1946b439360a9b04cd875ac2ed616eb058d87cec3d0e1d1b052382e943b460ba314a187d8c157217c30558879c2a35b1771050485a14bd597ead8a98859e2bd5b17710bd18282429a216b9041d830ec3ad6176b0a8d85e1c2e36098714a1879c43b460ba3055882e0c547974ad8f4282e0cc95b54c9145d512b63fce7f2d0a4b562b628ea))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f10b8087eb417a21dc1375957ace104a72b2b759c2dc413e20a45375055ace100217813f1951ace10021fff0bc09f4cad5677eb905f39e2cae567080104c98564c178a344904d58314c299614ed2f50916842ca24ae8bc59dbccc134a0aa505a38239c182e60b38f16902ce75de379f1153994cade670a052cfe53cce10021dc13a9955cce10020b710bc087e041082489904f882f443b6217c50ae287862fa671f810620830d49a6726b10afa5d4ce10021fc13ef1594ce55de30bb1890877f2b2671e970aec9c4ca92673c7b0b6a5c4ce3d2e1e2d2f21584ce2f9a0be72f195f8ce188217d4af19d18cc134a0aa505a38239cdbe9663394868285a8c670a052a195e8ce707e36a8ad19c2dc4299616cb062982d4c3da60833128685fcccfa616890588830c2a8670b47047396762886771fd0b735e0ce18960a4b06298594c39963ffea819cafa460027098a019def8c81261d4d3f6987d9c11ce0a052de959f4e16e2366d220a97fd2b7a70be7044b8545cbba573d38600875c42ae216d10b9887602bba70b470f8b8205c2e9a69d339098779c3a2e1d4732c25a74e164a14a51abd8fc24919272c90e6f5fb4e10020b710fac826943a4a08a50552827642bb216d933a987404160216910f48856443e8e1797056b8275c106e0c370b2b85d5c2d2e09970ba69994c11ae458524f68765c160a1cf90b64824e4d8c27b410a7959d4e3e2e4653048b8205c2e9a15170ef38239cc0a61d471a649994c3a2e4e530bf39278c298e08770e3b9f0548b0a1e8724f6875ac3e6e0bdb0b1d873e417b25892a729c72dc2e5e51fd05475994e17ce7212a329c5d742bba083d04738205c2e9a1517048b9814cf0a6445332299614ce4260a273dc95914e184e7b92a229c5b1cf72578538e709ee4ab0a71d173dc98531c124e71fd04e35814e2f461d6304b3873dc2cde0a1f04df85c3c3f1e721338fe5ee4e16e23f0905fd85fec100e1d6b0bb5873ac3fd60b1b042d820ec3d0e1e3b0fed99a4c3de208270bd38729c158e16a70f638571ce4265d8527c282f1cdbe2203d0be359a4e17ce72130ef390a4c181e08ef043b85b7ca3fa098ea149cf5c4cfd251dd05ec8d324951248612c4985f9ca3fa7210ac49c71dc2e6e1f37059b92524407a08b6a049d984cb2261ea11a648225c17ce531305d387b5c15be1e0f0a9e830142c5a26fca989cb574f7fa0ae7268994724154e5f98a689dd84c3ead751385b2876542d3a5ba2a289d8ba492c579138ed598202b22708170f8b8545c5a8e0a05370c82f9c15ce153d044b8239cac2576138b169790aac270b472fcc5984e3a2e1de70a739551494256a13b1749fc0a94277c13040b5c84e3d4208970b0b82d1cefc57c13ae4085f9c3e2e1f670ea39fc0c10a61e5306298254c29961dab1a5f98202a02708530f298314c12a614cb0ed58d2fcbc2177e38b168ab747ae23f08a3f1c281462117be3844b93b8c2a7a1de70f8b87d9c3a8e1d173af15f78e178215b50ac68567459f575e385739178c299a0816a2f1da78c3e3e7d4335315a78ee3c60816a4f1dc7f4e42171e38bf38539cbdc67f0316a398ba2bdc70a173771c5ed45b7d4ee3a67185764102e14cd0ef387d9c3e2e1d47048b8745c5a8e42e2b171c73e49c4142e3b1748539c2fce5c83270c5338e99861d4d0a8b9638ac9c70c1528b182e52f1c717b50aaf5638ef2c60816b471c20043ffe5f030ee0831842f021f81042083104186a15f50a7185a0c2b7a0b050f0c924f43fd14b6394548200416e21799042c830842e226d63a06e85c029ac7155b05ad875ac11d60bfb18945e58e5a8e0be704739c58a92c771e904005c58e168e6162a8b1c75949e456163a2318751c3a2e6a630bf387d9c29ce1f1705739698cd9867f02ad31c779cb9016a638e6b859dc2dde173f1a5f8583c29960acb06298254c10a61ecb0a8598d0a88c70b69060285ac4f232091733d18780c12060c3f0faf82eb4ec021e4b06298532c29d967a3a8e18745c3bce53a2add1c7ffc103a34db0b6e5ce8e3f020b50a9d1c751c8b4563a38eb285f5429161c8b06298594c13561ccb1a248d55a8b4762e92b119468c142e7cc3103f9068aa34708010fd29248a83474ea3231187594f2465d98a751c200416e240230eb29e48c9e4633c926a187e042e0216150ee087654cc861eed20808532c39960c530b299170c1066098b04d58722c153a15b50636821b413e209630f048cc329e4708011fcf82eb4182a14cb0e6590fa43b2a0c530b298792c135615330e458292c2e563449364185c04178226af0ac65e48e17da1c77060a9170a924708010fff821943bda1d950b6e830ac9102162aa711c532cc8861eecab11c782c78063650a311c2004f5b2207f291187e9410ca0b94a911dd08c17da1c77060a8b22412a60acb17cf5d08ee0321e17060a8be7c2996081d062982a742e16098b056a88342804708010f0b85f9c142e0c1505d69eb645f3e14cb05658314c12a6170b04c587d4c15aa20d10f5a8770410c217650eca82a748b8565c38ee085c028b871fff3d6c876542dba0c2b356c858aaa387080105b8826443b220af104eb8235c8d861d56ab61c24e446fa17b8a361c3054175a168d0f258252c18a616530a65856ac70057cc38bc59f3a43f156cc38ef398ba299870b712ea1854b43a5a09a70ed38735c2dae167705d785bbc3c7e173f0f8f85334fa8614ed0a6582b2c18a60953042987b2c2a1663430b078301492856343985f9fc0ce0317d438bda8257aba8755450f8b9e50a9a871d65294085bd46892219106255e50e3ece0a0538a199a0a928757493dc15c50eec8608e70a8b82d1c17ce5748af21c5dc43fe2080925c15d90e2a2e0be723c15990e2b26344904d5876ac18a6095306258532c16561f8b0a768cf24e02a0af50b7a875442d0564438fff8564c689209ab05d58314c2aa6148b0a65878ac111614ed2f6485b54bd4215bd0bf085f528f074b832ac15ee0effb236b12cc182fa2970724a53fec82c6c293636b105f4875ac2dd6) (ReplayFast.packedGroup 6 0x4a9bbe8d9d26c18a61ecb04d58258c188a6ee90b3e82072e93715f30a558789439460c4531f58258ad13728f9191f87b2c2b960c4506298254c3f561dab33748258aee3715b33e8d8594c10d666e8bd8dc5d0c11862aeb155d8254c12c60c6b337450c6e2da2150cbe8dc26cc3b660c5304a9826ac15962772b28dc8204c5ca357b0a529612ad2371ea11a949be54e021511bac259486c41026ff4bf0dc30043f9a2f832c25882044bc214d50e6a8525412d21e1d04ad87794482d521b97c19612c41023bc4be0dd212c2ecd5c1b9c5a8d80418020847163d823ac2e822b08bc0ddbb8c9c81581bb14c9fc0cbdc5481bb7ca95fd4dfea5e6ab00dc214470ad401b840087fcc189614cb0fd587bb439da16e3044682bd43dea09410aea82392e7d715611b84959aac7d709ab0ed58314c12a615f30f298572c93d555eb8ed98572c51f2326ebcf5c572c155628f90e51527aeff1608010a7482104107216390b808789417820c45043c9b94412c546eb84298294c3ca61d5306298594c12a60b530a55825ac3b560bcb147c8728c11062d7d04b18207418da08451e83523ae179a3b20b875c572c90d550eb84d5876ac18a609530a558572ce0d54f6b840091c643dea0af50fc082392f6d70bb52c0887bb4608276e8b9b5c220c3e860b43132750dae3e065c6abeb5c7ffcfcd60a9eb6b5c8a1cb2d54d6b85b88af24d941556bb4b591e2c3ffe67ab0533565aee2d60816b4b5c231c392e478ab8b5c751c3ece478ab0b5c2f34658a5f8abf35d212c133d5e6bbb358d4a4e02216e6bb35d09ac3c2d566b851698152ccd734871097519ae3dda14cb05658314c12a61ecb05558a3e4acb1426b8fe68abbc7d3d5c6ba8358258c98d70b430bd6873b4c8d714cb05658314c12a61ecb2435c2aace0d728f90b51541ae13561dab06298254c295615cb15758a3e4b6c157ab85da8229acf57484b05b351eae175a3fbb0b768a3e4159609530555884bac7570c01141f8e0fcc5e63e890e6a853543bd21ee51d0f516ae2a467f2b3a5597aacfd561ce7178f82d1c11ce7c10bf55d82ac18015eab8e739212c2c921e490fe283094b79608170fb38751c3bce0b710a738245c3a2e1f170bf39b2aec05609f0a655dfc0c5b7d74ab8e739dcacb15667cb04739772ab1571575266592f2c11ce0b472728582ae2cca1e6531fe5fcae3b6a63cb369595cacee571ce72a3e55cae39ce1de70f0b8751c3ece0917050b9212c48a20bad0b12820cc608208ecb695c739c909616250fe283094b79632bb040b8751c3e2e17e70f0b87d9c16e2522b25158779c48a21d2d0b3b823b429962fff06298214cfe054a2b8b318798c48a1522b8419830cc14660c530b298254c13661e0b0ac58794c2b9614e73f819072cc0c21f3d045e98a0ac057083305198314c12a609b30f058794c2b9641cab3e5d2cb42e9a14cd0e6f56f2e11ce0b4729e552f2e15de174d05b754f2e3fce688ab1e5d332c11ce1ce72ee5d212c14921fc506129c72aab973aff0eb2823b42dea70150e418538cabf171cb841682d1cc3971fe72f655072efe062d47380057b2ea8961de70a738751c3ece09170bf38205c2c2e24510a66828cc12a61e53366582b9c2a7a68f2b665dfc0cacc14ccb8ee68739c90960a490b24879243f8a0c25047382d1cfe961fe73b2482b9afe970b692f25826542fce1d470fb39392c10660a3306298254c13661e530ae59152c8b0a14e70e8b87c5cf496664b04f39092c2dcd454b86008599412ca1eb70bf78587cf496664b0fa796e2c3d1d5e4b8ff39512c102d4e4b85b88245c3bce09f0b325c794cfe065e20bd25dfc0cd7215a4b8f9d852ec3ad608eb0e4d87c6cbf15424b8542927b2f8971ed936255712e15b254d0b625cd0a43bd14c4b8ab58726ce129544ba11698f34180e4fcd2c25c2fec798a2e10a425c7e4c3fce798aa825dbff4172a404b8eb2829d2ff1716a9040e57e2e78c61770b7c5c274c3de63af0bbc5dc064172a1e152dd151e2ec5d27f032c2856e2e10860a850f68854343af60b7b0fbd875ac2ed616eb05ed822ec130e0a3b30f85162ed4266ee2bcc5c2c5c80660995049e8545cc315518bbb64827c2c3170897309987d9c95155e8b85da8755add171d5705d69fb2429960c530f2587b2c3d1a351d0b4652a2e3a8e09170ef38539cf915428b8a3a9222af9174af30e8b9422c140a448b05f382d1cb115448b8f4b82384b265588b8f169a22ed1e60ae6a445c78b4a1ba608aa845c2da4b615608bbf858d4a4c1657f0b8ab582bac7ea21d6b0b759fd743e0e1e87060389aa2b6170be70f0b9bdcc169a0b472b798239c8c1a1db50a3a9fae4142e1f170bf39fb24175a207f0502878b4a0267ee90a658732c159643e906298594c12a61fb30ab98792c1356153305558d124bbe6286738018d4a4e0160b250a528b4846af654c90e4d8266c3ad616eb0f838291c58c9700bba01875ac39360bfb0bc390fcc11d61487163282e1c2dd6149b0ab89c2542ba215e7040e874541586158ca1f9c561c90067202aef9dd01488666af305628571439f208f9380185fa496c609e70af38d4a43dce57cd054285514e80654c90eb596cb2ade71f5904ec9c8443e2e17e738fe5abce143271fca579c7a84f1e61db53e7958bce2ab6210332f45f3ce17ce0a050f168a87c11ce0b471b6d82694816578f38bf387c5c91e568f38aec9250a91e76ab30b5882f9c142e1e170e8b99dccdee71e2d047382d1c82aa1616b3b9c2d34c5d2207f04009e0cc175a3f9f21f48532c39960acb0b658314c2ca6095305a987ccc3f66157304c58792c2a5608ab04d5879ac2a660a730e45824ac2e561f530bf98d124a4e668e33139853648d664f330b80549cecb920800b139c7364d1c54273840082dc4bd661eed18dd8532c399643b304a98314c2ca6154b041987ecc2a660a73043587fa4ac0a573304f885c043f5a0bd10ee087f04dd42168d05628d23c3b62177537f050ece10020b710a658732c18a61653041985c2c2a661c8b0b6a95814ad66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b05038246c12b615db0a7d8536c108e1529040c9bd9c11aa09e50f0e85df44b956f678bd18525414aa1e1d1b65853f43efa27e30a4e5ad9e18021f010e4a85cc411aa526705fd85fece6d21d6b0bb585df43efa0b1b0a7d85a1c12462d4314955c59e180231092112985ac61960b1b0f80872542e621d6b046a9499c13ca09250f0e85df4628d72678f528e2d2a4cf177130aa8a62c11aa09e50f0e85df414d240670a9289cacded234570448875ac14120b1b0e688a4aa80cf616b1a2587c6c3ad608eb13558951c3d5a1cd131b45ee9e143245a6add3c76942d4a2d2118848c6d4844a1c9b1a628c32c3ad61c950b988235413ca6934a2d3c2dc46db675273f239d36c2ef20a050efc96c9c2c921e490b1287b14184a14970a7387c5c2fce09e705738579c3bce09170e8b8751c3ece09f10419830cc14661e3306298594c12a60b5304d9852ac3de6096b0ae585eac51f25c610e519658411061d6d3393c207412c62e030a8956c9e122e1d470a4b87c5c2fce09e70ef38745c3ece1d9331fd5349e3b2649daba93c30042f4615c10f80872542e6250bb2d9d9489c3e4a1ca5049285614cd0e31b51d90985ac3ec608d5058d879b413ca1d6b0f0e8251c4f915227a5e385de4140a1df9048b8779cf78e16490f628525c29ce1f170bf382b9c2bce1ee70e8b8751c3ece08a91228830cc1466165304a99be2c2b965c60bde3c751c3a2e1f173b6352f1e636a5a4b1d90985ac716a521b05d29d95411aa0b1b0b8d827943ad6176b0f0e8236c167608fb0f038316c2db60c1935b095c1c2aba154cbb63c5de4140a1df91a5a85f9c3dce1f670a7382b9c29b249db366382a24ee8e09e6b663c2004142e09e70af387e141152680d2d1993d1c3dda170104e4853a451f2172304e58594cdf154f47b4a38b5f2ee8f2bb3046a827943c3a49470eb5877ac3c3608fb054885a843e52155d0aa6876b429ce0ae70a6c8285c2bce1f852d1982bb2d28f1f05113e5251e2ee20b1b149587344c14226bcbf23d281cac8e7647040296722ec8f498726235591e2f461f25049285614cd0e3b2130b587d8c3a620b1b0f36875ac3c36179b3f0c5311e2ee217a334c39961c2be21d3121c3857942da246071495875ac3e36089b0f0d85e6c160e17870475873ac392236010a43856ec5dc208d50fb185254447943878600876042ad61f6b0eb5823ac5f8e26bcb2c3c3004e3364187258387602d30f47e32d035261e3bf21f312e0d9d954a43541878ab58f2d43ad60a050efc82c6cd50e292ab343c5dc43e4a0985196282822d50f0c010bb89681c960e1d812008855ac16d61f6b3808875ac2ed608eb042d82b6c2d761d7b04ad8241c29b608470f348306467ba08892b838279458c157078bd187874165214950e4c821f4cc0d4b078bb885e8c2bca46070eb58726c3cb608db0f0385e1c14121e69060c8d80410223ed30f1487874292a3165046a8bc043d76176b0b6d911147d6a66078a7e884ca8c0f16bb12c994ed2b40f0bfb11019b9ea940f0c010bb8824f4187a208105fd87fec180e584b0eb5823ac2dd61f25058d82b6c2d761d7b0e4385a6c29b60aeb060c876042bca16d11495874c414120811054c8fad43dfa1e430baa85e342a1963fb860085dc43d322a6f325d9d76c151215f10e9885d14b9b60b17044b9d36c2ef21ea50f92828143bf26afb104082fec180e1d6b0b7582c6c15d6240914955abee10020c0105b885e8c142e298b373d9aaec11aa08150a4a878742f7a587b0ec0855ac16d61f6b1ee1875ac2ed608eb0fbe82c6c14f60a070f838cd4c3f3608470fb18a4ac6026151104718214415920c490ed682bb429961ccb06298594c106617730e7985cac13e21705049c82ce411921dd905419b1ec15cd6e7b860082fec100e0c070eb5873ac2dd61eeb058d8566c3af61efb0e43855ec15d6342b0ec05b1eed57608d5040a852543c3a17bd39dd961ee2da21e29149594ed42e361d6b0bb58786c2f361e5b046d8276c2db63a290ab48af2c39321d8d04ac83122e7770c010bd1876042ad60b6b0fb58f70c3ad6176b0475829f43efa26bd19a987e6c108e1f6304ac8312411c61dad05768532c18a614d30f6585f2c97c21f11147c9066ad5770c0104f2857943c3a1d810bbe82daceb6a176b0611879b42a8e1692b25dc30043e021c950b98998ec162e0897285dd2cecb6766f3b17c18281453156f3b8a6a8235413ca5a3b0f0e85d141122272aad9dd612c3e4a3eb2a59dc5dc42f460c3d104082fec2ff61ffb2c25875ac2ed608eb0f928306c1636085b056d87e6c2d360847149582ca439a21e11050485a6411222ee110e9598ee100a1da90e9e88feab47717710bd19df6c3ad60c1b058d8216c15b6292b30b582ca439a21f250504878447d660a9b04cd85a643c3a176b0b75853f410fa0a6904838291c426577db8bb88726c13b608fb0afd82fec3c0e17870504878746c0209850bbe829a4b736472518f95d76e3ffe719b050b8225c2e2e5cdb38ed9276e90961496b8edc5be4162e74db0efc90b6c10660a330f198314c12a60b530a65852ac2b9617ab05738539c2bce28f9248a50b6e112e0b17266d5736e100a1d3d1b315336e29ce64daba6dcc424410225e2b26dc30042ee21fff25ad875ac2ad61c9b05fd85e1c128e1d81050485794102209850b8b882046c023ed312f18549469a54b5b8f7582c6c2b3616bb0ebd87bec390e616b0f9282014140a15e7212d8525c3ffe08830b8b82dc42ee24f9b047585a6c1412160904f89c054108a0aed0a658314c3d9609ab3b749bba4103a167d04b15096e15ce149705b885dc43ffe171727cd823ac2d360a090b04827c418da0aed0a6582b2c18a609530f6597184f3d54f9b860087dac12f61ffb0ec08820468555b9b8bb885e8c393609db047d857ec17f61e070bc3828243c3a36010fb18261414d2087d18f982ff42a4a28c0b8cdc73442da24010b0cdd9d542e01419b840e82aa410b95e9b8419828cc3c660c5304a982d4c299614ab0ae585eac9229) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x722f85198254c2b963e2f38755f0be2e1a43f7044b920ba985f1fb52ba75d0be3e621570aa17c20cc14660c5304a9852ac2b963dbaa417df53c3f6a574f0f509473c149216490f248309448a208330519980ac18a609530e69852ac3f1615cb19e49b3842d4651e12e3095ff4e39e59d7153782b9c2c2e0bcd31e48808ce1ad71cfb9d182002a39f1fff23c59bd5c7f763487367099ff43ffe171705738585c179a63c91e5a8808cc6c253b91b5882fa413ce205f2cb08579a999f0c010bb88c81c5cba0a710a6882b449e9e155b0eb5855ac39361d81050485ea43a8a2556a7a7cdac4a7fa0be8aba7ded3c48a248193b2c5ed3e10660a3306298254c3c161e530ae59b38474fd7d4fa4c787d64134a1d2504529d93c3d421fff040b8238415ce171739089b78412a60a330565876ac48a236db1c015d93ed31e0ae71b6d9893a8c9f1fff3ec78be0c9e6e08170b8b8a01c2c2d624f860087ffcb7ae438f1228828cc12a615cb387596c64b8c27d8f17c193cdc102e17170b0b8279c2bce20811e5a985ac3da250650f9882c6c11aa1d6b0af2827942c761d81243287872871f5d8f3ec7c7f34fd315d8f8fff93cdc102e171705738585c410216d9331996002d31f1fff23fe5263e102e1fcd30478238440462f83279b9cb943ffe1717050b8db6cd11e3fbb31748d21c3dda7cc30a658732c18a6165304198792c2a661cf33c478585ca6f24224bc47c55d48bf25658b447c2924a236573737fb8585ac11f1fff2c878d4a42ad61f6b0eb5823ac16361f3b0b4d8211c5a420ae70b8b8d804142e36db2deb8585cf6ee09e7228789144aa1f0a3330b096c628a1f7b6b323587bb2b21f2f83279b85dc42f461fff0b8b82b9c410236db2deb8585c8d2e38b52dd387b4491d6616b19629a3941636171b0f8d82a143d0a16850eb585dac11d671670fb18282417b6163b061d82dec13f61d070a438acbc2fb24cd73c6b5bfde3c9224510419828cc18a609530a65852ac2b964b5739fbd73e43d4553f78b6a98fdead661700a1fbc7534159a1ccd2c5b87a84a76e69f732fbc205c8bef08e105735e7de3d3e08e10b875a7de16d27d7715378225c743208170ab08d4a46e12156b05b587dac29d60aeb0eb585dac11d61ceb0b7582c6c3e761f070f1d85a6c108e1fdb06038b4846c027b7704f39bddc143262d5240d8579c48a20a3304a98794cabd56f778b739b78412a60a3305f98914496ed7b778f68895ac124a68e4a5bbc279cafea62e31ec085e14e96d7d778e6c853642f461fff1d0c8205c2e2e08970f7385b9c2ec215611a948dc24e7d6156b05b587dac15d609550f2a875ac2ed608eb0b758216c15b6153b0f9d875ec2a0e1f070b238246c2bb614fb0b4d8211c180e2d211b0092edcff6e09250ac287d8c3efa2e6b05fe5fede2ee217a305d287d142e8a1f633ada8282410fa3927144f88ba2976f1ed1054297a92a76f1f590e928a9bc2bb209d90b6c8205c112e35290ab582dac29d61d6b0bb5873ac16361e3b0fed82b9c74321ee70b739b78412a60a3305f982b2c48a236db050b9d2dc3da276110f9882bb42bce0c6d04368b6e46cd974b785ec94264aae21f310f11825e2b16f1fff10118be0cba6e4f370b8b902dece6e15d90b87988dc2fed4f378ffd8f824b0955737be9b8adcace6f3a1905738205c112e31090e9e8adccfa6e4224b19bcadcc984a7d378b68931e2ba6f1fff05b48225cf46e0a49061287db4b09653571d0c8205c2e2e3601311b882048d2e1ed134728285c150a16e738b391d5c3dcd7a37a11b82694b0961fff0b8b8205cc46f20811622508dedfae584b29ab8585c3ffe3cb51b6d85c5c6c020817104091a5c142e1ed1347282a1450ce71671d1a87b9adfaf0b250fff85c5c2c2e7bd7040b51f5e3da24824bdebd946cb74d5bd7bbcb8914410660a330f198314c12a60b530a6591044e1d62aeb0bd5823b43e06161314445675e3f6a1d65294085bd43f8a0c4b05258314c2ca6174b0f65822ac1356090b0e65872acd9c26a99047685a8c3b2a16130b36828542b855cd7b6b59235c2b3d4cd78ab68590c13721eb9044e8856af1af1e1d0bd18a0f43ec548d78bda9162ae1af636127ab82fa43bd21d4f0f989615adeaf1fb53bab53d5ec4ae335ebbabc81fc690e6757b670959628eaf3e0504005ed5e103a09630b3e95ba296af1f03380a823b2a6af17871e628f24286af09530ae59b382baaf08010fe28914410660a330f198314c12a60b530ff98782c295615cb0bd59b3842d461ea3165f820743a860b9d04b1876543e060c410e725a95e3e0614cb062992f82a4af72e5250c5895e2ad62d830eb585cc43a620b1b1348875c2a8af14ab356c82aaa88af14831a7387bb2b0af2d83102f5a15e11521f851cee853a2a0af51953dcb92a6c18da1fa334cb82bb29f2f34872cb05de5e399a466aabcbc760410a2173114955ee5e10020b713b8d91bacbd366d9728ca853a413e217c130cd5b65e1266153306298594c3d9609ab0e65872ac922969978a6582b2c18a609530f65826ac12c65c6104419e7aa9d2f14cb062987b2cb8c22266a34bc2654162e37f32dd39ee9ce4ce615514338db6cd92d7c978e5782ed42d5d6c978ef38245c8c2e1497050b8305c29ce1f170bf38279c15ce1ee70e8b8751c3ece16e70ec985be4160a16c9298b9dc6c7b6a1df90af3822a4d13614e8a98bc79243d8a24510419830cc14661e3306298594c12a60b5304d987eac12d615cb0bd599ba451f20963380a853a4a3c2097d0a89822a416466050a30bca62ce2ce17790a9287c943bf26b6734c38db1495ce15e50b6882354102a14950f0e99b9c3ad61e1b0f2d8236c13b61569040c8af2c2ab27415053e8544411c66de70f248285c3e2e1de7048b8745c3a8e1f6712289c054186651510ada5b79e122e1d470ef385b9c15ce1497050b8305c29ce1f170bf38279c2bce1d170fb38764c160a7af5344d9c584953566e78f7582c6c2b361d7b0f7d8ab2a95cf0c010ec0855ac16d61f6b0eb585dac11d6) (ReplayFast.packedGroup 6 0xbe70a8b82b9c100a473ec680c739c3fce1e17047382f9c2a2e43f70bfc877e413ce15e72e309e7ac11066726d480c739c3fce2a6f580087a84414e08e105f382d1c11ce1517263f82a94112e3f8f0f0b8239c6a52156b05b587dac15d61d6b0bb5823ac2dd61f070a7d85a1c108e0c074100931fc2ef217f90efc87b9c8bee14d904f394264f5ea691ac100d17dc2f461ef905f3931fc6c023d810a3885fe43bf21e5504f38579cf5ea16c51f9d82ff414fa1f7d0bbe87d8c124608e30aa6876b49d2e0aecd800d9ffc154a0b473fff8795c295e089f263f5fffe2a2e57ff0b1b89294673a6236abffc2f9c8e7d67ff8a8b9a3fc100a6dff29ff8795c87fe2c82a9ffdf7fc102e43ff8e9e957fafbff09af055391cfadbff15af15d28535c8e7d55ff860085dc495fe17910fc8858dc494a0b1b0b8d8226c3ad6176b0e75823ec17f630830bad856ec6d8a09e5052a8c9143bd14aff85a382f9c98fd52ffb67f87694775e286f10818a4a2d9ff2b5d1b6285aec2b761d6b0e75855ac113673d2b47fc239c168e0897307f543fe2bca431ab07fc205c17ce4f7ebfbfc77e4e85d5f7f8bfc87b443ae14f7fa63f85de42d4a1f250bfc877e4ecfe1ee70f0b9b5fc50ce0ae70b738279cbcfe15e6b6bfc286415ce0c010a6c8e8648d2e7e471040857043e02173105fd875ac928e0a893663579fe160a16c9344d9a15aecff1e171d0c91a5c2eba09e70af382b9ca4fe627f050b549fe143263fab13fc5b9c50ce0b050b649ec6ca0ad4c7f8b5882c5c8e7d547f840082dc4fc5e629921b5971acfa5e4c6b0f5191044975e2d2f0e558254c18a616530e9982b2c3a560c6b0be582acc14961ced26b59bf843f5a0ae30aea827c47c5e0af5040e987243aa21f0d0b8087724af5d49bf8f7c9bebae37f1fb52617952fcbd7e62e9375f57afe3f8a46eeb75fcc6ec3dda3fbb31778254c29961ccb0a7c8574c3f16154b06298594c14ea170b0e4598b7c2daa3e2f2c9f552fe10021d652b119dcfc3dda3fbb31748532c39966ce106298594c3b2a170b0e459cb7aee7f1fc53e5755cfec7464933271151cfebdde1fc50562857143df216f90a7c9e37c132a1fb50566930bc7f7662e90f5095ff4d9c2763f1537564fe10020b712f1f82f0410621e8905468785410395e3f8400826343f8263f6bb1fc2b9cffbe403f044b908fc3b4a14a50f0b8279c2c2e0bcd23eb508fe2bce09e70b0b9b0fe3da2443f31b09f97c179a6f1ea21fc5dc42f460bfb0ffd973bc3ad608eb05218e41a807f5edf04005ff7e2e1a31bb1cdd8254c3f16154b30ef8237c2ada1ccf0af39f97cc6c20bfb0ffd8301c3ad608eb0b7582c6c15f6169b05758b484fb9a092d0aba87b4414ea42df05385877e182a41dfb16f9012c3b295edf8eb28d55cac461d950a6587f0418a617010bc587e0467924d42b96fc30543f8253f6b16fcf8bcec0142df8400830042ba20b310ec082e042e021fc11f1782632f1bf781f2d8f85c34cbee2a6f2bfe82b9c112e17710bd1855b4bf3e08cf04179f97cc6c20bfb0ffd8301c3ad608eb0b7582c6c3e760afb0b4d8211c15d62d21384a8d804125a1ed10538973bc2a620a43050487d8c2d0a20fabf2fc30042ee2156d190393d3c5cba155b0ead82d6c2eb61d6b0bb5823ac39d6156b0e4d82f6c2f0e0c3b0a5d85bec99ca2d21384a824b43da20a710a9882cc414121d810b42820a4cdc95f9f8e9e9f67c13cd4f9f85168c424636a2e5d1aae876945a427e69054d87ea42f52176b055d890f2fb3f4d9f0b0b9b67e145a5bfca6cfc579c2ee2320727a78b9742ab60b5b0eb5823ac2ad61c9b0a5d933945a4236db317487bb429961ccb06298594c10661533050b9b27c14e2153125ae828243dce168515c35b27e10020c0105b885dc429a20ad1050487604151215c136b15c27e18021de905f492ff42f52082914005bc7efb9a4bfd0aad85d6c3ad61ceb044d9312ab63f1fff32fb9647c2f7e083f054f8743c139e162f0f9887f3440464f3716c19cb94d31e4a18ac8fdd87c147e1e9f0b87824bc3e621d3d0fe68576440462d8326705d87eaffa0ae7040b874f43c2e5a1f8fe68808c9e6e25c70ef49c35c5a42169b047587dac45be205f0ea75507e3ffe0a9f04708743af03f1d4d0fa6873343ffe7eef2df785efc147e1e9f0b87824bc3b9e1ddf1011857643a7a3cb512c456fbe414e57fd3cf7977bc141e2023279b8be0c816d5def8e9e980e4cbde3df31011902dacbdf0acf29dc8c992f3df1fff041f8277c3a1e09cf101193cdc796a5256bf77d17dc414d5eefbe178baa49ede1fb50f0b98bbc8ddf24513d77c20cc14660c5304a9852ac2b967ceeb177cfeec690e7cefb670884bab9df0c010bb882fec3ff60c070eb5823ac2dd60b1b041d85a6c15d60a710a9882cc414121d8104148f21a9edf1e173bb7c20043ffe77af2a089bebc9cde3fbb1a438c6ec3dda09530a658732c18161f8b0aa5858ac18a61653053a85c2c39163e2f0b5182a8c3dba51e520e48538c2daa32c91cc8539be3c9224510419830cc1466163306298594c12a615530ff98522c185614ab04a587e2c2b96088b053a8f8bc10021fff0b5182a8c3dba1e9d20e482a342daa5ea10a718b41adf5f722f12289a8baef5f36db31d755ebe3ffe28f90f54853a410ba14d90ebe52ebe295673f6b9d7dc8bcfa5e28f8b1d7c7ffcb7ae5aaf3e578feec690e31bb0f769596412a614cb0e658552c2c560c530b298534c1066170b04c5824ac8d5e3e2f0f81962bc103946af855187d0c855d5aaf84d585eac18a60b530a65878cc78a142af9edf9f2be3c9224510419828cc18a609530a65852ac2b964f2eac57c258c153a1e9d0bd688904ae5e1d750ade8e644ccb216d4a797dcfdca53208ecab97c2dc439da0a8d0a658732c2eea0c530b298899c2a66348f28c55f4be16e21ecb0ae58314c12a614cb0a55876ac39da1fad0bd6827c412c61c850f819006c15457e2f85b890dacb8d6441104a9874cc15960c6b0e769704447016a2f9fdd8a3e4ccd5)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa705eb82fbdc1c315bf7a406838616aef8410fb785dbcaf56473eefb0ca9bc39ce484b0a6f6bd87bcc289810a9187be42df214e70fff8779d4ac2a36171d08280c2ace0a37057b879bc2c3e08bf0adf82efc161e169f0aefa55842b9da3618fff85e94124e0c5704db85cbc3dde0bef0ff78287c3ade1df70ba7823bd2ac315d90470a4e834ac3080105b887bb439960acb0b298254c15a61c8b0525a0585c7421fa5063282994120217d519eb85bd302c316030f01857b47c51de6184cab3e859cc21ef97d30739863ffee6614a10826dc3fde484b0f0f799863ffe0b490fbb9212c3dedfa618fff8548c2df214f91efd87a85a0c2cc614a1082d24298e0a970e5b87adc3cee0b770fbb873dc2a6e08770f9bba184116dcc618fff85e94124e0c5704db85cbc3dde0bef0ff78287c11de1df70fe785d3dd0c315d97da09b0fc179a5d5d0a5291f5ba0c308011aab87594159609530a858539d2842086505328765411464100e7d0c5fb43fda9420fbd0c7a8c2d461f032d4c65e862ada7e5f31b082fec3ff60c070eb5823ac2dd60b1b057d85a6c15d6092d16909c253a743fb4149d0c74f4db3de3a1ca108739c3ffeb5a105338599c2fae1fd705378207c167eaa2150408743b6b430b47531082da42bb2bf210473aa6830b430b1b044d875ac39d60bfb0bad93d3b534317a348d08587416c617630fd3a820323430c016a50859943cca1e270f97857bc16de34871fdd98ba4e852b1810f7696abcf2261d3d0a658732c12a60c530b298552c2c5614d3041985c2c131608d30e45a4a85c942fd00c950c53bd854280a17e8070a862df21f4f0470828b411aa16bb0add875ac39d61c9b044d8b484befdd4a18a8b82f9dfe41e4a184fc880fda8426df9040082dc42daa42732b5985c043f820bc10ed88594413e21fe10fd685f5416ea168cc050d0054ec09ff218ea3a82037e43080105b885a443d2209910ac8876442f2e0857056b8575c186e16570e9eacc842ef216f90a7c8765c11c26d9f2d0f85d5cdd1608d6d990e248411ae0805047087f344b8e4f3717c18808c159236b163c087ca42eaed4210f768532c39960acb06298594c12a616f30e798292c15561ef52dbc8748c10f25a1ec490c5c34690e3fbb609085d5c100a08e1671070486acb21eed0a658314c3c963e2f040e87a741319ce21a7cf82e5c29861d5705d685bb448821e8cd310f28843a8eaa210b4885e5c10ae0ad70aebb8883544349bf58c0728863d2e150f0f07857dc17eee220c910db5ac2fede2218ea3ad085984217790562857143df216f90a7c85a5cf1bdcc21bbb785a5c8f561d56da10c7d9d3081d4219a4395963284309950ea3bbf05e04288210f7c8779dd04234871a637a086b2d61cd74b208d2fb1043ffc148107c086156e0977057b9a5ab20431fff05df85f5c18de1d3f2ab57ff077082d8412425825bcdad5efc18fffaab05af820ab706379212c12ddd7c18fffa1704392e16b704bb855dc2eee08f7057b85bdc13ee1d37392eac1047f7662e92d579e44c3dda153d0aec83014737609530a658732c8b56164b0aa58314c2ca6170b04698722c1256f9c10b16851db0b83dec115377e70610021d6532719de2c2daa2e7b2b9f95acdf48217010f5e85f84178209152f508258c103a1cc30ac677b077082484b6c20878dd60823fbb31749e44c737609530fc58552d758214df060a9412b758308010a6f82eb4182ad240d560c200416e21fff0a91b2d042d221e9104c8856443b221f470e4b85e5c10ae0ad70aeb85f5c106e0c370b4b94a042bb2175757a08235c100a0bcd38b498f243d42636157208f2d4404625c72a68877a4a772099705648817c2b2e1f290ecb82c14172e1f850b7c95b0b5e83170d1fdd9b384100a666b0b7c853e43b2e0b977da087a84e9d1fb41b61f9f97c3b4a0b250a528d5ecc6c1cb41e8a085c35f882954158a0b0d042d5de3418592852946af5c34185d6830542dda14cb05658314c12a6178b0f2587b2c2a166ce120ef755068392081ccaa0c200416e2172d1a5f9d5a429961ccb06298594c12be08530e4598544ad6665c2d8a0f0204e37dd1418f8bb79032283ae411e5a8808c3bd20be929dc9712caa31de41848b8779d3081ee41b6708b2fb5c830bcd6dc0967231c8370113e258556c7c064d62cb20c532c18a608530f659fc0c6df5fa4185b887ffc3aca64e33bc595cfc5cf646b30ff0878249a65d241a8b1829d4151a168d05e09d44c2e01fc418b018780c120615ed061fbe1043e9a1f5f05d685bb429960acb06298254c3c9676011f147e106176a1f5edc20d212c397dd841a425821fb30831d9358c07a1070b02721105a39b004cc965e4ad820c239c3ffec9816bc085adc2aee1777047b85bdc14ee09f7392e874dc2a7a15d90502820b48b55d7818fff85c5c2a2e9b8124ed71e06b74e6336c3c0c5334a0520bdf6dc0d8f24c6c19b818f2489144affa083305198314c12a61cd30a458312c29961f8b19e482f9c162e1497050287e4deb02170f42c08283beb03153d044b916ac3a9aa98142c088a1df3018581a6659772bf30308010b8f8797c2c5a55cb0e6f6a6062f9a1e16e4c0c252513031ce724ed8a9bb6303152377808739c11cede8104fc87be5fd030b47058bbf403bd0316b16340891443fce0b4705f38545c162e4c7f7e8085fe4aa1e09e6e340c7f9c168e0be70a8b82c5c98fefd010bfc877e413ce15e71b6da5203a5030c010ab58781c3b02086905ae60a062d761dbb0eb585bac2ad60bfb0fad9495b99036d6b50408543be9031779263f6d206129a0b8904b6652067f7628f927cb692063d961dcb06298554c1896084b19e487bd3d1030a330f198254c16a670eb22088abac2f563b06f040c301c4101a0818402931fb81031fb54f80930bbfe037f7f185e98d845cb99f0184a49144bde031d4d056687b34399a36db058baa4043d8a1fc50612891443ada08330619828cc3c660c530b298254c16a609b30a5587bcc12d615cb0bd582d1d1a02fd018e7387f9c11ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb69048bb72c63ece82d0ce58c7a843ffe84b105018318c14c61e670ab3828dc2b7e0bbf0aecb074309631fff769885ba58662b0b1061387e5c3f5e0c6f0b37accc361631fff0bf3bdcc42f7e16670feb87ddc3a7e16bf0f5fb3cc47d123001397273cc63ffed7d1054f7dcc63a7aa7310a638769c10ceddd0d398c751d36620a970b6b8775c17aecdd0cd98e2cc439ee1f3f04dfb574316639331049faccc6c6c27dc9060364cc783a20b3d05bbb474386631d4d056687334a83e23d30e9e894cbda631fff6418a10c55c62a5310fcb831bc2cde15d94b18694c7d2621747054b8315c2dae1dd77f688555bd26308050470b30c4d1d258e90bf3ac8c42bb2963104df87ffc12ce1cf70f9f85efc18be4c2f5ad06b8c62c0a08270e5b85cbc175e086f40e8658c62f4608050470b30c5846217e73474963a56462ec31059e82d8c16eecc810fcf6c8c63ffe1f77059f85afc98fe085ee118c7f1c296e1d2f0bd7872bd558208aef618da3a4b1d2cad0e618c2b343e9a1d6f0f8f8749c115e149f0adba61042a3d84318e708531c184e09270ed38219dfda21f26e418c275417cef7d1056687334a83e15d93cfbaff45bfa208e105936ff4611c21e56efe8c5e8d9fa21cbd13538727b9fa315175ba88829befa31d474be88a9bbafa398510baf65f462bb2e5d10ef385f9d7ba2152d0ed385b5c2cee1e3f0f9f8d2fd6ea214cb056587c7c18a609530f658542cd9c22cbf04af6f746168eedd0eee8c2c9d30a214a6f6e8c225c11cec1d0e6e8f574583a21e574c2882d5baba31e9f4c288237bcba30b3d063382f5c16ee1faf05f7824fc5976156b0eb587c1c680e147550e88727ba3a31d3d0e4f82b3543a3985105af7074617cecad0c0e8c2abdfda3e7e171d06fb462ef216f90a7c82d3ce13e17cee768c30042df214f905a785f3c640e52570aad8756c3ad6176b0b1d830ed31c217a90598859e395a31517416862b461802085b043d854d43a6a147d05de853042e5182d18bf3a03443a9a1d17566882015f221acd18e9eb9345ccc21f4d0e66871dd5ea20876f268d276c2a461d930f6687d34399a20a7047082014c072a0d1486891cfc3b3eaf5105cf64346187e91410aef6834628ea6ff531d560347caa21f1726939276c2a4614e767a86bd46100a9410e7a8c745d2ea209d55ad06dd467d12d7519f1d962b32ea30805060bbc54428ea1d3d047091d75d4222df32b8c8785c2c2e0a1718dd87bb440fe09530a6582aac18a6170b04d582b555aa2f7a14348820735aa316f90a7c8279cd3fa15e7384f8f80c2ab5e55184ca87c5c3a2ef1512693aa545ccc2484b6f608297b52a315230a73a2547c7420c16f8a8c201532224d277a2885f1493b61523105387c5d04a2207f040b8539cd9c2fa51040ba3145b4a2b2517da08785c142e15e72a2bb9143f4a308175528b69463d420a17103f91b6354a38c5159288279d81221e16d928c2f355c82603910118f2d4b8962efcc128d8d84180e16eb05758b2ec102e14e770c8a31478f221616fa28e144521221f170a73a9143c8a314c30b516914693b61523040baa1443d420a174c28c81fcf5b2ee40d428c30042ee2f3910abaa9e44c6c20bfb0bfd87fec180e1d6b0bb5823ac2dd60b1b0aad878ec2d360aeb63c885be429f209e742488579b4f23bb9163c8c285d0f23207f2a2b99d5b77230c010bb885e8c2df214f904f3baa442bcdf3918b0bb8645072216f90a7c8279da32215e6c1c8e9a450b2215e76ac88279c40fe6ce10b518530c3c2e0bcd2dfe75646b2c26ce11bdd8572c12a64ce8c2c8df9a5a32209e764c88785c63764357604872646179a3cb5301c8817c4b8dd1919903b9a45a741e1918bae98d84c7920bcd0f0b8c6ec12a60aab7b4885a8d812214c36b487da462df214f96b48c279da74215e6f348c2f34a771a6918a559220415558691854e85a743d3a0aa30f818c143d52332073f2fa16849e9e1f310aad82d6c3ad608eb0ab58726c160e17870a438b484de824ccf0568853442c461e230ec0828243ec61e1d0bd49fda450298491cbd087cc4de820ad10a6887604141217a90ea29fab43dd217391abd6424628fa49db4f888205b812331bb04a982aad7e2316a339b587a8b3e231f170a73bcc442eba636105fd87fec180e1d6b047585bac2ab60adb0a6d82bac5976b51104f385be4142e54574e887cc46b23209e70b7ca0c443d422cbb24ec9c04306230a172a2b881fcd9c29d11a22b87a8c2d46161739b5ab9043c2db51185e49e7a4150a1ee9060c829646af585118ea6be446414e484b43c09f5ab32231e930fc98d8042f0e08470eb5823ac2ab61f6b0ffd8b2ecc6c2335f3e259712c3bd20be90f9482b2440be24fd177ea58443a9a5028cb08c539c102e1ee70b738279c292e15e70b7c82c14f331ea118fe6bc844a235ca11c90890895e42335291fc79bfd4507d92118f5287c945eaebc113d198a0fc6a51bc1190408fe3c17f60c070eb585bac1636159b0b5d82baccc2994118e9e823847be663c9297f8808cae6db811cc08827e513019811c4f08739c3ffedfe163f085814104e17970e5b85cbc175e0a6f0f37b9f849096156eeff0c7ffc39c21f470a638309c124e1da70b338559cf836e7e18a9187d35de01c7e195379276c2a461ef90b7c853e43e9a0acd0e66a8d85ebc2e3e10a96827bd8bc1e3e1cef0b17842b4e0ad70f3b876bc117e9840cef0c789c10ae1eb705978587d3081f5e18b4885d1c152e1f970b6b828dd3081c5e1bc0f87e9c2bae0b770fd7824fdc1c1e9e1adae88204c5cae340c4f0c200416e21fff67708740416020af10b788725c2fae083777709212c3c6deee18a9197a2dc741cee185b887ffd29c2152d0e9682cb4134e1da70b6b859dc12ee0baf0b77827bc127e1d3f0f9fae10439da15230f7c85be429f214cb0b078314c2bb21e4b567087c7c3f6acb40d670c23843a7a5a1f0bef8e39c8392095eca70ebd84176adf610a918529c3f6e1eaf0aafaa38331c31d8104148847b51c37c970bdba83842c3a) (ReplayFast.packedGroup 6 0xea1159c482fa43c2e0ac94d6482a8c298660510af38962413cd9ac98f818f8bcf6adaac9850b85f9c29ce0b1705a387f9c16e21517044b8751c17ce08e704f8820cc1466e88106298254caffa0ae70a65852ac2b96080554648305cbaaee8c9040b9fae5d4221e16f464c2eb411d9a8c984ea93cbd308188c98ea3bfa03e1931f67044b87c5c29ce89810a918745dfe9180c9d9c48d4a3fe931d470bf38a9bd1a92ed490e73a6d24162ee7490ffbac9c46db61eecf3a4f6d2428eabb490407b81242fedbb49cfd89fae3b6930be7402466d2616d20b170bb887f9d269283490604a5e243e4d93498eda82f9c168e08e7775860d2611cec1d10eda82f9d2f1236daf6a4c2755bee2776f4c20635263eb209a50ad287494154a15d904ec85b6411ce1ce70ff382d1de2920c174c2082b9c86d67410f8a4c2754162eae492bfe98a65af6208170a3aa41c417ce15170b73b0dc43dcdae498f50bf12415ceb271238c93814102e1ecb0ae58772c2eba147506298254c2aa61ff30625876ac10960be745848cf242a2ebc4906098258c3e06cb88fe24d606c15cdbc49f4248205c2ee2156d1a9482dac29d67f5d0bb5873ac2cba0a5d0a7d877ec2af61e750f0b87f3569020a4cf424c205c6a520b6b3fae85dac2e0e08fce824d5c64145a3aa8f024c5ed50f21a0498a7385f9d00931fe74bc485de43df20ae70a8ba8dc4168e55450e9e8238411cead50cbc4e1bc42aeae3890a8bbae24b0362d474e58a1e44101deb89840bace245d3dcb89840082bd448521ef4d9c4c2badaea216eb704078e27db129d8905d387b5c113eeaf12c0d8783b3b1355455fd87b626132a8f090bae874f441020c3d0eee82fec2ff61ffb04038301c3ad6176b0475873ac2dd60b1b0b5d8721c12b6169b0bdd855ec15d60b47057398a6564e21eed0a8b87b559d124c156b8473a2618021771534482e442f2214d70fe68a4ab4d1308010600879d48eba1e170fe68b90c12fe709504f38250c2bce14830abf96584882217ff0a55872ac12a60bff06298594c3e161dff0bc58202c14960ad50aff8cf242cfe09ff0f3f87bfc2dfe0aff0e7f853fc11fe9f090baa872543b02156905c085c0415521c7f0ebf82dfc2efe1f7f0472829fb3e130c010ab287b94af2e09f4c784c2d1d661215174b8475c263ffee708cb84cb7cdb611e709a83594f8410eaf7a105c58237475d5db09847382b9d64e28b0941588785b16131ced05d68285b661308e70bb885e8d72121cad16f9ba3c5aea2ad090ffd823ac2f761ed4d684e44256a121ea51f53af0236a131de905f487b5448be3fa70f0e828d43aba1f54dc84e64242a2ed750cc84c5dc42f46fc090f968b7cdd1e286097084a442617f222def084f0424100a8e40e084f58243d4a36010ef482fa42f0e245f0eb58787410b61d5d460487d53ac13bc090eb585e1c499208051eaf618262f46156d05fd87fec3ad608eb0f9d87bec3e0e08471b0091fa4100615630e49826b4100a2bfcfe04c20158811bc09842d87c1c4d8e2c574604b9bc4755d8c09860085b943dca1e1d0ec085ca410d215e8e204ea024c632d8090a8ba3903b0131ffb04758211c7e4da809e8f8a4fc417f61ffb0eb5823ac18360b1b042d8556c2d761f070b4d8211c3bd20be9122fa9bc4180217710f72876042e5275990a50a6fc418060b351b0082fc42c219bf18bd18545cdf824ce504018724c6af614b937a064fc79be21d6b042d8556c2d761de905f49495c48be17290f72a2b439be30c0152f885b943dca1e1d0ec0b67c4eb31a5f18a9a874d4177a1e1d4cf8b67c62a2ee8f0ccf8c30043bd20be916d8875742aba14c16940747c610f6147b0e3d875ac2ed608eb05fd8756c3d760887052d877a417d25257122f85ca43c3a1ee57378febc43ea9a6f18faa8f87d15a186f18a8baabc3f5e31d5d0b2e8dac43d4a0802f578de38ddd61aaf1fe7882d1da5e20ae72aa2a8dc3a5e309950573874f42c2e08e75ba8b23c3f9e3e4f105a3a73c3b9e3dc716bd8673c789e2099510408301c2dd60aeb04738585c6a52c8f0f278cb7cdf1e2c4f1840ba13c776e20a16fc78f5d44168e08e7398c8585bd1e3155b1f0198bcb91e349db495885d7441020a2d23aebadc4621209e74908a7dc43c2dbf719b6db01c3bee31fb54a1067dc63ffec0915f88852ac15560c5304a985e2c3c961ecb05c5829d5aa820874fdb8c28b5d6e1bb718bda8d51c99559b7185dab8e83d6e317f92fbf97f35d3c231b530086cdc613aae3a10fdaa4883c6e32d474e5868dc73962bfb0e1b8d8a65d102b2710e76bb5c43f6ad7b0f6b8c205d6ae273af05d6951fcafc1b5718f0ba95c5e2e209d54c20695c63b5650eb04a98550c88222aeb0a418230c13ce15e73f0d8c55be2e3c671048987e1412c615e70f81ab9c43d460aa3147c8550d49027e1b300d6b9c629561cab06298594c2f161ecb04058292c67924f6ae338c2dc554e209630536827c4771e0885191f6a9c6290a1f03191f913843d45b2718a6582b2c18a609530f65826ac15562aeb147c8dc1bb8e30b7104298294c3ca61d53314c8314c2ca6095305a9857cc29960b2b0a5587d2c3b560bcb147c87a8c2d46081d1f179eb843a865d8104c1641c62a2e0be724edb01c62a46089777d8a25437f630b47058bbbec33f631ef92c0d7bec76f621ef9047395ff5ef63eeb105736dec611ce97b0ebd8dfc0cf03597b1e9d882694154a57fd1aa38285c40fea69126558a3e43d4616a360d88f8bc8c9e1e16e9d8e06c5dd62175d060082b9c142e3547103fa9a4499561ea30b518205c7c5ec1b13172882045eae1e170b0b82fec180e15cd0572875ac2dd60b1b0acd85aec15d617550e4a87604844a475d0f928ecab83636a570f76606c63fce0b47047382f9c2a2eaeb0f758c2da595a1aeb1fd588245c2fce86b10a7387d9c15ce08171aa39fc0cb90186b185b4b72c3f563fcb10bf38245d45620c170a3a8b7cd05620ae70a739a8bc3c2d92b18a3a8b7ccae31a2b184ea8539dc74182b18fe6940cbf963))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb36990408fe3c621193698e8b85f9c122e1f1747d48275428eaec690516bd5a5019292b10e9e82b9bead30c010bb885e8dbe52dea90ec987814120a15050afb874f4100a08e12b8c94bfd025282810b5d87aec2b761dbb0ad782d3c3ad6176b0e7585bac3e9a156b0f3d82fec16f6089b0fad8da9cb89609751b5882fa4151e0a4f102f82c1411b217cf24708530c3f0a44e1055185c0c110650ff28f28760418a614a10af9855c414921e24f634f7aa43df2f86905f3b7ca5bd5215230ec9a1bc43a9a1f4d23aea01a3f0d3dea905248309448a2083305198314c12a609b30a558572dff521d4d0fa682f9d00d3ca110f0b7fea7bd521d932a8799c643d420be77db88279b1f53dea90ec9a4ea43b6afba904a4b06a4182ee7e155107eea7bd5215230ec9a0745dd628ba973f09fae31753dea90a918764dc4427eb8c9d4fb6a5bb52dea90a918764c182e9b71050b776a7bd521d934cd47b6a7bd521d930524825243f8a0c251228820cc14660c5304a9826cc295615cb74d4a66a7cfc20c16f4d4f7aa43b26c1a9391799c64aa1eb1810f5082abdf6e214cee0d4f7aa42a461d9344648305bbd531d4767548a9bbdd5341cb0fb6a92a39d53e8a904ca8525c3f2615170e739212c149216490f2487f14184a0b17044b82f9c3ece1de70e8b87f9d99520a050f8b8539c2fce08e7048bbb0a448a2174d195d828cc12a6e840e654c2814affadf2905a38239c2c2e5e190573692a610027f0333258977cf4961ce92c8282ba3d1531ce70a8b8525c162e0be74854858b5c15190a9ef948585bc1530897040b824f4168e08e70ff390553be5315754e9487534399a0b4d0a6687ffc2e2e1ce724ed829243f8a0c25058b82f9c2a2e08e71d0c87e4de6521e9f0593af4a3e653e329049e82a94112e772af194c225c74321f93049e828148b55bd298b8f82814c3959d29e6948764c2c4a8980e694c779c122eae290bbc87f1454de08974f148739c3a2e14970f7c87d9caffa0be70ea382d1c162e08e70f8b87f9d42521db57bd8684a7bc52b811060b604a63a7aced1187dafb43bc5309d55024678a62a461ce724256b8a7e1920a490b248792412921ec50ee2830943e2e9fc90e7387ffc2e2e17e70a7382c5c3eceac290a8b8b51c112e0b4705f38239c3fce1497040b87e4c140a093d21458db6bd8536cab05b86b0a616e2151705a38225c3a8e0be7047387f9c292e09f10fc98281410660a3306298254c29961e5368148205cd996c028e814c78b4a8960a1774648785b80530ae70a9e9a3ccd802e8c9050b67f263a2e1fff0b8b8739c10021f675564876d416dacbc90fd2829942c4e09013130820cc18a61cd306259da6397931d4705b8827c410660c330519878cc18a6165304a982d4c3b1614ab04b58572c2f561fe7058bb27242f6e1fff3c4c9b38410ea09d54c209cfdc7c5e1f03040e8258c153a1512e4e4c2ed42f6a14e774409e264affa175d05a38545c112e0be7047382b9c182e081732fb82015d1e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fe7680cb3065b4320aa50aecbfda3b433df296f548548c3b261fe7710ca506541021d9f53748547bc433dea90a918764c3fce0acd6fb887fdddd62e3710edaafdc39833dea905b4a5064132a0acd2e6b65067bd5215230ec9ae0659862b3710a8f6e067be52dea90a918764c3fcea6e90ecfb9f8536e2165ee80cc7f9c13aa801904caa9ba521518019ebf487d642bb20ae76f5487be4102edea90ec982b3576e2dcf0ebf4f7aa43b2687e9040b82b3509e187e98ff3a6fa42fee5545775866fa7bd5215230ec987f9c159ade290edaa034415cd93e9852487f14184a24510419828cc18a609530e59826cc3c161e530ae58239d21520b17044bae7a5dd521ce70ff3b1ba4102db9e9abfe8739c3fcec9e904caa4da393d3dea90ec9a87a43a9a0bcd040b9ebbc3c2da1e9ef548829c15cedea90ec987f9c100a08172a179ebbcd9c215e70f0bbfc043d422cbf050b69ba63bcec6e98b58828b556d21f5904d287494114a0aa50aec827642db2b3690e8b8539c122e1d470f8b85f9c3ecedea90a918764d99d2d0494474733a7bd5215230ec987a846a52156b05b5853ac3ad6176b0e7585aec3c761fdb7874a03a428ea88e9a63f8305be1d3dea90fe289144e42257fd05198254cdbc180e9dfb495ff3fed34c7f0ffb6fda7bd521ef939089b78412a60acb5db482b9416aae76979b49d2dbced3dea90ec98785c142e1f4d260a6eda7bd5215230ec997bbc182dab698ea38539c3ece9368f9b4c7b44a0c9) (ReplayFast.packedGroup 1 0x14e70bf38779c54de15170e8b87c5c122e0be7408c82d1c3ece1d4749f4604663ece1d4715378545c168e0be70e738239c112e0b176f548548c3b26))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b50 : f 50 = false) (b61 : f 61 = true) (b72 : f 72 = false) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 99, 100, 123, 144, 153, 193, 206, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 100 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h99, h100, h123, h144, h153, h193, h206, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b50 b61 b72 b76 b96 b103 b113


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x18ac1ffd079685cb01cb41ffb0bfe03fe86ff417f807fa1dfdc1bf82bfa05fd0cfe04fe807f61efc0efd0b7e81bf06bf415fbc05f839fa0cfd0a7e027e863f608fc00fd0fbe83df05df40efb86df02df406fa1d7c0d7d0abec0af832fa097d00be0316f868b079f41cfa167c0a2d0116c3858185a142d0216033e860b70416001687f342f980f9a0bcd80f3037340b9a19cc09cd00e6f0f660d3e829f42d98359a0acd80b305334099a027c18cd0466e00cc1f4d07a685d301d34369b05a60ea6835342a9838fbf02a60ca6831f428f8129a014d8793039342c9a064c0a4d0126e1c4c0c4d0a268213001343f1b07c6023e85e3437183b1a0d8de158c058d00c687a305a34351b0c3e0146872342918091a188dc10f8111a008d003e0f8683c36170c070d058680c307ef7c3a181a1a150d02860c8682436010c1e0d0b06818306834141b83ef05ef40f7a1bbc0bbd01dec10183b7a000d0ffa07fa85fd781fd06fd41b7a15bc03f50efac2be833ea05bd04fa0cde826f700fa00de87af40de81d7a02f5873d033d429ea08f41f75fc1ee80eea1b7501ba0eba835d6157405750cba805d079d41ceb859d069d414ea16bc06bd0d5ec04e838ea0c750a3a023a861d7821d001d43f6a0abc0fb50bdac0f68376a03b50eda06da856d702da0cda80af43d682d6a1ab582ad00ad4396a1cbc0cbdf0a5a0a5e812f41168016a18bd822f002f43e7a0f3c173d039ee1b3c0b3d019e874f034f42a7b029e0c9e824f402783c7a0e3de163c063d0f9a83cd05cd40e6b059a019a874d41a682a6a1935c1268026a0e350b1a0d1a808d61c340c350a1a810d060d7e083400350d1e83f505f54147b011e0eea8375438782baa05d5c1878287a19d504ea00ea87b560ed416d5036a86b502b5405abc39a819aa14d5026a0c6a8235600d41f5507aa85d501d5436ab82d500d54087a1d540d550aaac0aa832aa095500aa0f2af8395059540caa1a5402550e2ac18a808aa1855002a0fca83e570bca03ca86e5417281b2a19958265006543d2a183c0e95041ef0b4a034a86a541528052a1c95812506254007a1fdc00950f8ae0f140fdd0bee81f705c540e2b0d8a058a80c543a281a2bfc2a280a2a0915008a0f0a838561bdc1a1505ee828500854382b830501054302a081403dd0ff2c3bb81fca17e503f20df282f9780f9077941bca15e405e50cf2c13c81bba15dd00f202ee83b970b72057280b9439c819ca14e581390639433ba08e400e5f0fb207b285d9413b80eca0b6580d9075941aca156401dd0f6ee0edc196504b28059039942ccb0b6e0532809940db818ca1465e04641865043287e903e9435bb0bd203d286e941748074a0addc3b482b4a05a50cd204d2806961ea416a5035286a900b77e1cdc0cdd0a6e82a900a94194b0a520252862941148014a1f25c3a4809ba18dd046e0692854961924092500928037078940c4bc0448384a0c250a120c128209600241fc507e285f106f14178b80f1077141b8a15c405c50ce2c1388038a1ec507620b62f81b106b14158a1f5c02c50e62c1988298a04c50c6204628031707ae0fa283d142e88168a03458751035142a8a0544194504a2f00a20f22839142c880c8a0a45809107114188a175c04450c22e084400450fc283e105e140f0b0dc205c280e143b081b0bf856101614130a1e840e850342c3508150a02850e4206428521702420c42822140eb8010a1f0583c106d742e0a07041b050582f01820e828341416b82a0a0505864102414020a1e040e0501aee160406050d02808107014180b02020eae8201400083ff3e0ff817f903fc86fe02fe407f30efc06fc857e40bf033f209f9c03f03df20d5d077c0b7c81be61af802f90e7c833e053e42abbc09f031f2055d047c0cae8257600f81f7907bc85de005740ef386de02de406f21d780d790abcc0af03cba1979072e04bcfc02f03cf20e790b3c033c869e60a7802790e3c831e061e410f3801e07ee41f7217b807b905dcc07703b720db90cdc04dc806e787ae03ae42d7206b81ab90b2ec0cb834ba0a5d012e015c872e7065c025c862e4117001721f3983ce05ce438ba07380c5df0a2e022e82ce406703a721539838e018e434720a3802390e1ce185c0c390a1c810e060e41073001c0fec8217400b80fb3c37b017b203d906ec0aec817661f9c19d907ce807607b641db385b601b6435b20ad802d90e6cc19b029b204d90c6c046cff803607d641eb2175807590bcec0f3836b20b5901ac0eac835670aac02ac8656412b002b21e598396059640cb21b9c0b9d01cef052c012c871643b3818b20d9d85160116430b2085800590fcce0f98179903cc86e602e6407330ecc06cc856640b303333e099801990f4c83a6056740b3b0b4c034c82a64053039320c99c3338293204990c4c044c87c660f181719038c82c600c643a33c1a302a3205190c8c048c804661e180e190b0c8186068641433808607064183204181819040cc00303fd20fe90bf403f4fc37d017d203e90ef406f4857a605e809e900f487ba03ba40dd38267006743d3a0e9c169d0174c39d019d214e9034e0d4e823a7803a07da41ed2176807690db4c16d03ad20a9d02b40cb480a770e4e04b4805a43cd01cd21669819a069a414d202681c69f0634064e851a408d030d2086987ea03ea42f521ba80ba90a4ee049c05a900d483aa05aa40d530d54055480aa43138395214a9e04a808a90054822707ca41e530b940d94834a401380a521f1dc3250125201290f140714858a60f1c06290d14828a008a7f0e140614850a408503052082985c701c742f9207c81bc901e4e1dc80dc90ae4817206724139300e40f6483b240d9035920ac9e02c81cc9066485320132431930464006487d241e902e921b1dc0e9036920b4906a40aa4815260b1c031d0ca4825207477c02903c920d1d0a8e028e864761a480a49012487120247418938512011243092011c08490024c3f101f12178903c40dc482e2780e2076243c3a0e1c161d02c4c0c38343a198904c4050e87a2707440b4481a2435101512028980870722419121c1c0c1df812206224111200881f090784c28380e121b09058401848742706840a84814240838121201098382058240c121a080a090104f0e0406048102430101012000983fc060742fe207f01bf101f8e1df015f102f8867c027c403e30f78077881bc435e015e3e02f01cf10678853c013c431e30478007883dc42ee00ee21b71c103806e21d710ab802b8865c6097001710f38839c059c40ce3c34e014e202710e380638851c6047018710438801c07ec41f6385ec01ec437620bb003b10ed8c1b602b6205b10cd804d8ff000e00d887ac41d603fda16b186ac00ac419620fec17ed0258e18b008b103f6802c07cc41e630b980df681cc4366016620331e1d300d310a98814c064c417db01f60f18838c42c600c621a31c3bd81bda02310af60e18830c605ec14310cf6827b007b7c1fa02fa21eed0de805e880f460dd015d1077685bb0674413a3807407b440dda0ed016d10368c35a005a21cd106680a6881347863406bb411a200d00aed0fa8c2ea036a20b5101a80ea88354702a80ca88254402a03ca20e5185940294404a202ec1c51f83140514408a2085000510fc8c1f202f2207910dc805c880e4706c80e76833b42b200b2214ed86640264409da18ec08ed0076f07480b4881a44352005221f6d85240124431220890009107b6e1f100f110b8881c406c44162301880e88834442a200a23e191001110f0885db038442c2303080d0882844042038220c11c08203022081100080ff083f86076c1b6d0bf081f806f8417c3c07c016da15e102f00cf0807861ee00ee10b7080db075b435c3835b055b415c202e0056d0e70c32d819c214e102700c70fe08e000e104b687d8005b41ec30f360bb081d8436c016c20361c3ac01ac2156102b0073682586166c01610f308398019b42cc3c0cc034c202610e3006308518604601da106d08568069b40b438668029b404da09a01c6d0636c1d402d4206a10a360250f822807c8408da0f20186d0b90c10d80e42006d0d90059087eb707d60bd681eb40640375a01218788038842c4206201a2105d6f051001d6808843840184214218108076b430420820002107e0e17c007c105e080f0077041b5b06e00ae08170433800383f0f60076085b042b580b5a0ac180b007304198214c004c10cd6e00c009ad00d687ab03ab43e830b56035681d04068032821aade1e400e410b20819006904148301200e2083104288008820aadc3080108200410fc007c085e0607801b8105c080e007607c1b002b02198104c000c087a060e801681034086a002a04055b80a0072041902148004810c40c110001021f010e560780f0b80038086c04160006021d018640032b402021e0014ad0700e160006010d008080012b43803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d0581827b413ea0bf505e4877244b930bf10ba84e72613621cad0444822b2439308fb0e7d82aac2b5617fb0efd88482559308eb0b7582aac2f5609fb05038b282499315b51fc88b62251930a550e2a859944ca13f498f5e825f25e931e4d0eab4dd2628b21e590aac875643a4a0bc5061285894110e0a6704538269c4c9131498ed582fea42931e23049c8b9262bf636498f558516a4c9339d112988ee2254931f3d0a7185a64296a15830f148579248931e9d0f364e1263d621e0504828d782409314830ab14fe263c0a09c497c4c7e942da9378985b38513410cd3b8996448f22467133d89059348e2612ea1c629ec4c713410cd2d898ada886226b1329890f26871342b3d29898bab8513413ad2189852a8715438ca26509b44c2b6c13b60aab0ed585fec17f62ca09e44c51d469112c8985c482c9a69133f09184449226174608830ae68558a61130b270f2682d9a7e131ec317f08af445642245113e8827ec2bf61cb50bde82aac3d560a5b0bfd8241c28b61c67130487e9a6c130bcd0ab149826164e1ea70f8382de42a4e2c089e04c224c3aa52c098f5885c9c2cce15670ad38729c294e17a71f78854b465a20a2b0f15854ac3a2608930b4985b4c3c661f130569871c43c0a33709f78c7ac47f620a2b0b15878ac2a561d130b898224c2d2616d30f1985e2c2fa61f130569876b4168a08c513b8ccdc438e2161113384cdc610021ee10578826443b2217310ac882a9c2e021f030f1482ce42a9216689338c2004161214d10e6882b44166217010b5382d2411861fb90514859a240e3081106044fec63d6232911a9885e2c3f16144b0e8985c4c2d261f5305e9826cc3da61ecb0595823cc4d621c710b088eac24d631ee11f984eac62b0a09c505848241429a20ad1045185a9c3e7a08c30fdc828a42d313f318f028271415e21d850ec88228c17ba16030e314f4c639ba0add045a4d4c665223ed09298c300413621c91054887a442ce21f670f2687134172e151715e889f44564209fb0afd82aac3d561f3b10a88599411da174305f2826324fa315b513484ef4613b61c5495e8c2b6c13b60aab0ed585fec17f6212092e8c5cf43cd939d18a3382134164d31d18578871442e013ed19590827ec155617fb04838ab463b5a32d18491830b4125a08a30bd182e8c71a31d430ef14a3466e2208569868c7dcc138920d184aa823ec155615da9ba8c7ac412121d2d05588228c46a33aa104a94f5462ff61cfb11804d5463ffe174b0fe585e74138531518ed585c6a42a3173b0add89b825ca32b611b28cf24415d1265185f2823b274a3159116084a94643221cfa9928c530c397a1de29e28c541438c52c518400852942f6924518aa6829541802154d11c84814614ca09809fc8c2b6c3db637918555856ac2ff61cfb1f484ce4614aa23919a708f6463cca098096c8c735414821fa492c8c744c12a5399184e885c02532315ab0f6d4c6463ab208a690c8c56ac16353e918bbe8a60416f936918aa689a4628ca0a549d48c23b4552309c904c04ca462fc61fe304514f24618020ac90e648924611da1ea904c04a24618022b61057482aa42d9209809b88c300414c21c6104c04ac46136209230e56877e417f21e710ab885e242e4929118ba68804262231fff0af985d2c173a1f149b08c7eb410da08a29d08c3004130216611108c72ac1556146a9608c52c42d62167904184e0462cba085d04764c046400209809008c2eac5c022fe18e55826ac155615ab04fd8201c424123e185558f78613f6162296f0c2aac11d535e18e388228c15a616930a954c78618022b61055087aa4624214549370c248c395a28209570c756456c20ae905be8272476c134e18e2a829543fca31209470c546c11f6177d05be8bd8656c20ae905768ed862e3a08ec95b0c756439d133618fd187f7246c31c55052a82df42efa0b1d0e76823b252c30aab047d4c58611f61cfb0555856ac2f7617fb0efd89f0254c31cab04d582eac155615ab0bd5827ec100e1c7b13e04c18613f608070e3d8b2825f4309f30af989e863a2608930fa98212c474335a10bd64f68638e21d2d04514d6863d6215890ec4871c253431e0b051582cd47d43092d04514ba862f5a1f5515c087e2a75431d1305154aa8612461ce30f7187a3279431e450b924b2867a4209229a50c2b6c49430aab0bfd4e2862f76087b0555856ac13f608071ae04dc862c8a172d04c44ec862a0615629590c788c2c460b0313a04f4863c4616230ea185d0c72430ba30481823b26243166504764848612461e230b118540c16063a219a2082e8a544309230a818798c3fe93c219de08248a5843167b04f64d0863c461623058189902504315f505fa8598c10593fc184e28bf062b0a1c709be0c799428a927c194a08248a778308fb0e7d82aac2b5617fb0efd8d7063c4616230a818bd02538309230bdd821ec155615ab047d827ec100e097d0f118588c2a0621409660c248c11f61cfb0555856ac2f7617fb0efd8e9025e831d4305d14dd062e861c9c93a0c5d0c11d93b41861e823b2568315030f1e8788c13f60aab0f8d8566c13d2179894a0c588c7c8221418e7182e8a7c831e230b118240c4c831d1d04764e9063c4622411920c298c174522418f118588c29da34418aa1823b248831f050ac68578c2e4930418545828ac2a1a2f818b168228a6f031c9d047649e063a26178a9dc0c28f411d92b818b898202a670314ed0a9c48e062c221c709ec0c248c2e4a098904b187b8c174529818491830f42c7a39009f40c5ad43e692e818f16871c26d03177d1a4082df275030aa10fdc4aa062f161d130f0548a062c7a0ba29e40c5a142c5216989a40c248c157a16bd04768c206107a0ba29040c30143a9208189780c5df416fa0a3d1d80c2af411d92b018f2e8517411d92301849185df416fa0a3d0f1e8e40611da1cbd05d14c40618021cc905648e0025c0317ab0e3d4d80612460a130f0982e8a54030c010574873a439920ac90a54872a4700308ed1400c260460031c7b1000c5eac1755) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2d0ed64c5d63d621dad0a96824b438e208a31c2482f747f6a1c93050585b543cea167505788718c3ba6169304554fed62ba61f2b11c482bc24f6b08010f588e0d43b5a152d0496871c41146384905ee8b8d42e021e29125a859343b4208e51d8a878842e261fd10bb98b2d614f2168504e2492d676aa23c51e9a8202c18160a0b0b898224c3926177304e58574c3e5625e49e9ac5b5439aa09350f10874c43f4a0af105798224c13a52e35840082d24103216b30f598724c2d2615d30b0582bc4486b1e410b6a4e0d610021eb11c2a85614128a15450b428761438e216430451876b417ba29550b6a87354126a153511aa8ed5459aa0a010ac887e0410620af1045887b4c79ab17130aa94b35610021fff0b8089d543cda1fa5048e873cc3f3a171305a549d562e521e6c9daacec54129a171304c548d56100209150ad2879b42e021729048e4a55610020c0b05058582c11261c930b49828cc2ba61f2b0f5982bc438c6081904ec8925270ab08010f588cf9438e21e050ed6824b411460bdd108a8ec542e26177304c582714129a389506058282c2c1608930e4985a4c146615d30f9587acc15e21c63040c85b64492b16410fa44e256100216d50e6a856942a6a1e6d0b8085ca42d313b158e2987b4c3966080b059582bc4103216d50e318550413b21e50908aca05415e21ed304e98774c2e2608930b4985dcc139608ab04e28718c2af21602940ac7cc42b221d9104e285dcc2e260c330e5987d24103133e58a96876b247cb08b90f0e8790a5bcb151b05d58a2424bcb26b10f0287cc415e131e58a9682c2243cb1fa904d3820043d623e450aac854943a4a0bc506128d694142216110a938529c54ca08c505628ca4414561e2b0a958744c112616930b69878cc29661f13056985c0438e20b490b7082fa415e21f1905c0859a254cb0b271fc28f51416f23ab910088dd246d122b21122885eb413f617bd0bc582aac3a260a5b0bfd8241c145632d11fd84d6962a4e09231ae28204c158a329105b3828ac3c56152b0593880443a2608930b498254c2f161f13056988f14714209231ba48ab246d122b21122885ac4156209fb0afd871f42f7a14d1055587aac12d615eb0bfd8241c3c0e3c2505d18750c3bc622258616826b2784b08010f58826c42a06156305e6826b43ee20c2d0a968262438e20b110ac8857042e0123c5840082684174217009ae2c7ac47a8a37490bd685e2c3f16144b0e8985c4c2d260b271fc28529c3ea60bd304d9828ac3da61ecb0595823cc16f21ec3159089ac413f61c710555854b414b63ab09ea2c248c2f76087b0555856ac13f608071ae08fe127c8b152715224b9162c5216850a5c4991615861445139c4a9164f0a09ab05d5856ac2f5608070e3d8d8045fc23f851022c204c16cd3f8585b382c9c2ef221f893c2cfa1417c609131b0085fec100e0aab0ad582b6c10f60b67059385de442f13e8584918e7e416ce3c2117fc8ac845592368904fd857ec3bf628c9059382aac3d5615ab043587dac3c361f1b05cd8296c2ab61f3b0edd825ec2ef617fb04838286c2d36145b0b9d856ec2cf60b7b0f0385d6c2bd2345905088a764294639d90a81823b417ca17431be08e4e25ff309230bdd821ec53820aab0ad5827ec100e16230f118750c648139f98f618204c2ef23ef890fcc79346df13ef9984482c9c6df32e79123c854b42b0a0bad0bc58212c28961d13044985a4c17a609b30b798782c2b960a2b0a5587f2c11e60b0915248271415a208a3043182f0c2b861e9d04a1485e63c9a2679173cc28442c223ab8933cc3004477209810f328515416ca36e90a96891e6757217ad0f14826842f16084b0e898224c389615330f3687a742ad123b98ae085f94757214550a9685994175a08ed0bc58fae62bda2eb98e898dae638961e6c935cc56ac39f53ab9840087ac43c9a17ad0bc58212c3a2608930a898594c3ea61d530b80871c417423a50939ccc9442b1a1fb90bf2876a246731e4d05934f4e62a4e08870ad38559c427139398600826c4395a37d8909cc3004136209230e5687e9c134e15e905938d164142229d90a518540c73b208ed05f285d0c28aa1e651becc260445521f710a5685214179a158d0ab1852842b7a37409cecc25b457d129d984008300412460ba30ea189d642cca0b030a2a85f94130215810b808544c3e261d13044985e2c29a61e2b140c8ca443b5927598600826c411da0be50e5e85154393a097d0f32854f4130222a90a50856a43ee2098d046c8cea43e0a1cf5057a824e43de23c289a2cc300412463e190fa98234c29a60ad30e8985c4c112616930bc5856cc2c96152b1948876b4185a092d045185e8c17461d43124c823b417ca32510e5e85634288a16450e4e85284126124998600825b42cca0b030f36851541252173d0bf28f2042d3209810ed485a9c150a1db91ef487d642aa20b05108cc5f2416713e1986008248c7ed209810f328515416ca0be5047682c0c57d20ba31b748a0663d6209b10616854b438e208f10fb8859147bd12be984918528c107a3f489ef4c300412461cad05d1820b43a861ff50ef182b042b7a09ec9b74cb3a465221dad0bc58744c3c161c4b10744b3a62c561e2b0b898224c1216164b1074c974429693f69860087ac4136209230e5685f9428aa1665047685d0c45521f710478871c42a5a158519d48289413e224690a518540c2ac614ad0ade8563429421c9c9234c248c17461cbd0e4e825f4145215a90a9e85a9c3bd20ad111144cea61802092310d482e8c397a1c9d04be852844882153c90d4c248c395a14a30a42852b42e4a158d0f1887912455309b10491828c42b1a08890b4487a242e5a16a10b9282e8c2e3a096304be4eca62c462c290f114cca63ce616b89194c5c4c2c553d299dc0825f25a53342105be4d4a6395a166505818788c13f615fb055587aac1276173b0add821d4105a09f49114c90a416113c2984148786258530b031a14c7d0c11d924298be987f4c2e261c930b9982ecc2dd208989be4c26c42cca) (ReplayFast.packedGroup 6 0x87b054287aac2b56150704038da7465a127c38600856042e9217911d088748412420b211621878cc126615330e998744c2e2608930e4987d4c38960a2b0e598212c16a632910bd6822c4109a14670f36857b47c8620810a53828f411da17bb0fdd8bfe415561eab0ee282b6c3b3617950ade821627c871eb10b7082b84294e1c71051e82b4411da2f030b534b10e3ffe34439a4e875a4708736b90e898752c3b39204386008248c2df21f030f11827ec1556159b0bdd85fec69023e831d08874841242251d15a089a0a7d070c010ba082d0475052683852282e8a75071cad0b7c87c0c3c4615fb0f558516c2e7615bb059c8a8843fea0b0504164bc0e39f22ff89b81c7be4522237109d81c811438ce08010f5387e9c164e17270f838569c2a4e17a705b382ad43c9a17ad0fbc85e2c3f16084b0e8985c4c112615130fa98714c39e6080b0ea985ac415623dfd15fe8210448692bfd8f588254429e22f889efec20043d6217910ec88e7f62e0229fd8e68871c263fb08010f5885c0412a20c210e78853c43fd22dbc997ecbd24143d22fd8e43879343c4d2cfd84d8827a466fa1f9905cc874443e121ca90bb4829c411da1725041e8721266fb092305228711417461d11041e8b5742f31297d8fc28711464f9217d8bdd85fec69012e7d8e9c82ce411f208d89d3ec25e416f21c56993ec7dc444fb08d90ea8824e258fb08d90e618778a48fb09b90a9c4e1f613621cad04f4854f43f3214ed0e8887fd414e2082c95dec2004289221bc91dec5de416f209d696dec23242cd135bd84a885ac24b7b0b4104c04e6f6112629bd8b25879b2637b2eb90bc5486f6100208490b348575a6d7b17d5041a877342fc12abd8bfd8201c155615ab056d821ec407924bd9e9e8d8042efa08fb0a7d873ec15561eab0ad5872ac2bb6083b0f6d8d8f27a7b17fb04038301c155615ab0ed582b6c3fb609ab0bed8d8f612aa2c1c931ec2aac3fb53a3d8b5e82af4647b0ba304768f0f6721a0806961ec23ec39f60aab0ad585eec3db6203d847682f942f292fdd95f6820d26fbb0aab0e5549f762a4209809deec5af4148a097d0b9282bec3b561f5a9aeec2554146925dd860087d0412ca0981047682af44a392edd8e90824843b3126dd956e8ec0275bb3d5d05d14ab7612460c3d04be85af449112cdd855585eec7f2124dd84f482e6271bb1c450fb84a37615b60aab0bdd85fec6c023f909baec228c125a1dac9daec7f742da92b5d8a6182e8a66bb097d11aec78f417453d5d8b968c9425abb1ca904764d576395609ab05d582aac2b5617ab047d8201c38f636011e944e9763ffe08570aab85d7415ad3c5d85558296a58bb1d130fa94d176693a1e6c922ec2f74120a1fe8942ec77dc533a319c902ec59dc3c9a179697cec757c3c9a08d693cec79bc3c9a095695cec30042d821ec1059c4f67612461e230b118740c5e81399d846c824e2533b21ed0f074c6763e1e2f2d0b148233a5d3b389d04914da762d7a0ba2934ec248c3c46162304818bd02453b0bcd0fb84f276393e1c4d046b4d2763ad21fed0b344e27639c61ee30b464c2763c563290904ec7be415d227c118a485c6a4e3b1c5105784ec76147a2b1d8476857b43cd9231d8e2a85e544a3a16651d8049476180209210e9082162623b0c01160e8719414ca14650e4a823b413021fb50ba18548413192c1d860085e54106a17e50ea082602603b17e517f648076155617ba9ff6c92846c012fed84c0825543bc208349df6c58d457db177d19f6c20ec3d5614fa9ef6c26045bdb17e50bca4d7b67812084a92f6c928413f539ed855582b6a53db1d1305158ca4243db1df70ea48513a5ddb09b10b84872242e493aed994885eb255db0c0104d88248c395a14a30e5e87b8c39c609e304768b5b45f5a256d0fb8820b411b209f50618821d47502158c96b6c73b43dda3acc92b6c300413621cad17d687dc4105a09f50ffa821d42ea20a310ac685f9411421db504c485df4144a0aed0f1c4c1b612460b030a818e4025f5b09b119d687fd43be216f10b924ceb6136209f1040485c925b5b0c030eec4d6b612461e230b118d0842a061ce3043d82e8c6d5b15ab040349ab6394e1c590a534aab612461ee30e7185632795b09b105fa8972413e924ad84fd82fec15561dab0e5585eec50592f2d847e853f415fa1f0f04678513c3c1e16850e3c8301439721dd90f398744c28e5212d8f5887c4c112614d30f15871c411460a0504c289732785b09b10ba8829c43be216f11e504a0b62e362e509816c7ac43ea60bd318f2871c26f9b153d057682ba2779b151b04fd8f33415d22b610b1182274620125cd8a8987c4c3a26089305b9878ac5e192ecd8b5487d0c3b7126cd8576830a2759b1cad0bbe827b42cca1db49e66c75ec11f609fb04be8788c1606153c9866ca64439f520cd860087e643e420b989ba6c25ac2b361d110fcc4ad363c6609330e8985c4c2f661c7312a6c5d643bb1394d84e28a5363a260b7298a6c5c04429b1d130a894f9362c0a09c49726c788c2c46150305a182e8a549b156305d14c9362ff608070555856ac13f6087b1d944e1363c461623109082c0c2ff608ed0555822742a362b6095c6c51cc2d960c030bec4f63611463aa10bc54d6362fb214730e398744c2e260a2b0bb98bc325d1b16290b428f2324d1b097d0e5e823b41606096504f64f236180a1d490b34892363c6615330e898224c14561f731786cca441389370d8fff8cc342bee1d5d0fbb4cc363ffe0b5d0fae853ba5a1b0aa90b548ea424a1b36010bbe4e4362b56087a9486c30dc11861cb69086c9ae43bf53e0d855587cea5c1b1eb10a8987a4c2ca61f5305e9826cc3c161c4b0aa58572c145614ab1aba87e2c2e261ed30e598202c3d960b2b1e7a871c43c0a0af11b7a8228c125a1d850f9e8538c296a0a1d0f364dbd617ba08190b6a8718c13b215750b014f3d61002152d0ac28c79456ea08a3048282f74103216d504a085c04144236e895bac7cf429c614b50b4c8243447c935758bd68c5d44f6a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ad0bc58212c3a260893051587f2c77771dc305e18ceee2b0623bb85fe8228a7b772d910faa4b6ee145a16e50a86496ee2f761c7b055585eac5bc921bb849185b743dba157c9b5dc72ac13560bab0555856ac2f5608fb0403871ec460124bb966d87452717708010bc58212c3a2608930a89857cc6275273b8fff82d8c11792b3b8f5887d4c14563da09e9dc216c67b61c83059c494ee3b8615130e8982f2a62771e6d0b4e8f8ee3e2a08950572856942e013a3b852787de438ad323b86008248c2d7a348105d185eec38f61e63053182aac2f560b3b05d58956c13013bdb8e258af6e3a263cda99edc546c10b608e90b1c872a4115208ed046c851ec3b561f9a9f6dc30042e820b410474872a4115208ed046c8ce0279b7178b0bd64b36e2be634db84498936e109617ac9c6dc836c2c9a0a4d04eb4836e15de1e4d0aab4bd6e5ab60ba69badc7d047d05275b855a875ba76b73eb3052d4ad6e3ffe1e330ea5876742ad12d5b8b2682c9a6ab72edd06004956e18020b410fa087fd262b739bd0f154856e3bf615ab0f1d876d26cb70c0105938ce243c9a26eb05b387d04132a1ced0e4a8244c6e063f1b1d08874841242299b05be823ec39f62cc10555856ac3b8a159b0bdd87b6c4639299b849185af469020ba30bdd87eec10f60a630f1e82aac3d5615ab04fd8766c29361e2304f4877143b31209b85bc82c9a7e3717fb040382aac2b5608fb043d8ec0416f9231b84d58f46e6d5a3600968dc219c3d4e17270b338569c2ace0b2705bc8b86e603617ad130dc2d14118a16c5190dcca444b9a0a2b0a958744c2d26095305698afaa6037178b04258744c112615130fa98754c57d708010f5885ac415620b910fc88e7f24bd71ffd04644e7ae2f76087b0555856ac13f608071ece4dbae29da08ec9375c300428ea3c8b047d853ec39f60aab0f55856ac3956096b047587c6c2b36093b0bdd85fec120e173b0add82dec3bf637111a408d80459122a530fd38ad2c7422158105a08719c3d4e15a7040087ac413620923115585b143a8a1727059387c1c2a4e08a70b2c8529c147a1e3d047682e8c148a26ab0538823c43a220859044e8778c185a1dad139985e2a4d5709b10fb889b847aba08749155c26c412460b270b9387c1c2cce15270bd38559c114e0b791895823c46c961ee10fb889b84294e1c45043a828f43c7a3add04764c4ae10021eb114a588b2c3a260b9304a985e2c13c21de904f48ef2c2e021f1304498534c3c561c711948828242f5a3acb1ba64ef2e3d623ecb0e3882b4c2d26152b194885eb43c9a0b6710218ff8c154d3ecb8504873446e9a0ab11d65c77143c9a212105b348b2e10021eb10a8987d4c2e021c7114b18282418221de90e888e7cc13d20a850fcc4ad2e180209230e90824844a3a1799052288d7413d1294b84008a44c3a261513108985c026c970c0104d8823c43ee21c45128e8e8442b020b411c898544c3ea60b33051587ba465222e8b0f2685eb43f16084b0b898224c38a60c330e598754c2a660ab10b588f7f463f92e8b85b38810c54420aa71c3e82814147a23529e45c300459122ff30fe28784c6c0209bd0a3e85fec3ff60807060382aac3d5615ab0ed582b6c167609bb0ebd855ac3b3609ab0a9d821ec39361795128e8dc4474220b4104d88e1f4147a2abd0476821d4293a26e1042c829c43a212ff39d8187b0c6e0620431e298a94c44a616c50fa285c9c38ce21f29cf9c7ac43ea629fd1816487ce3d4e1fa7059387c1c2cce15a70a9385e9c2ace08a7055385964294e0a3d0f1e8dccc7ae629d30e8982e4c2f1609e10bd6888cc46e7084d0a334f5ce11e21d9105708bacc11da2f010af682a543cda08010e258592c12961d13044985a4c12a6178b0e95878ac152608b10b58876b42e0214d10426830b4125a1ed10a338228c2d4e17430e31873e42b1a1dfd0f1187cec7d670aab04fd4bace180217bb197182aac16820b6b0ba848ace12461f1305498224c2d261e2b04a58228c3cda1d630af68c8f26e672353149949cce3a2615130fa985c0438e23d33860887344605935338b7f85dfc39fe08fe9499ca74c3a2614f30ff985e2c2f5a084d0a33888cc5f1132338a9485c0244671eb104918560474221dad0a96871c429a608930b25879b42bda08ed0fdd821ec5ff21eab0ad5877143b3608071b4e8947253a7080106008248c2a261c4b1089879b42e0215ed0ac0823b4742217bb0fdd821ec16420aab0f55856ac15b61d9b040385e54174615bd05228947246a70c0104788764415e216d30e898712c58261e6d05a0857b42ea208ed100e82daa54a71fa7055a85e9a44a724530bd34f14e74fa08570abc855da48a70c010f5387e9c164e17270f838599c2b4e1c670a938559c114e0aa713e188a8c2b823a1105a08ff8c6626209305028764415e216d30f698274c3a261713044985ecc145615530bb9829cc652221a29049c7ffc42261d131b89c78cc3a96349d0ece875a266271d490a53828f43c7a2c1310898e44e3a2629138a7987fcc5f1121138f5887a4c3ea61c4b0e38879b418221cd10f7282ca43c412c138478828143b2232e30578823b47d7216d29ff1c20043ffe3c630ea48529c147a1e3d14b1823c43b2232e30476857b43cda1c4b0e898254c3c661d4b045887674184215689971c26c4124617bb0fdd821ec28f60aab0f55856ac3b560b3b04dd8541c39d608070e9d89b843ee20ba3043a871144ac7172d0b5e8e34252c71eb104f082e4c2f261d130b8987d4c14561f8b0e388ca4467c93c638fff8e18c688534638e258744c3a9538638f19824cc2a661d330e8985c4c11261c93059985ecc145617930e59871cc3ee60b530f748ca44524621a3850287644138a08b11351c57642e7217589551c554c2e261c729151c20042e0215130f8982a4c3a2608930b4982e4c3c660b730a7987fcc2f161e2b04a58ca442f5a084d0a338be244246345c9491c278462470c050bf44848e12461d490f368529c13c215ed051e878f4140a08ed0ed6827143f76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15db0edd8b43c521e1f2d041d826243d5615210b6d82152775f0adb0fed8cebe6b9e1ef50b1a4f6be136226af0fb88d73c73da08ea94d7c216c38b60aab0ad58576c1876290e9357c26c43aa21ef50fb8858d44c7a08ea9657c55342fca0a311ae7826347c1a0ada9057c26442d613f2f85338a73c164a17c513938daec11f614fb0e7d82aac3d5615ab047582e6c2bb617fb04838516c10761e070f6d8219c180209b1049185194521e1de105f0826043ee235cf044482a9c754e0ba31de7cd65c3dea16f512c3824e4397a2c7c9ae7c30044fa20b210bca4a73e1802220f0ec7851944f1e27271b5d823ec29f61cfb057d82aac3d5615ab0ed5823ac3e36093b0bdd85fec2ed60a1b0b4d85cec16361edb0fad85c946f1e3e4f0ef08e93c130208750aa68b7b27c9f092315938a39c2b9a0ba29d27c26c412461de105f085d443ee216450e2282e8c2bd215cd048c85fd4110608289bc7cdc445ca1278f8600826c4395a1fc505098d8042ff61ffb04038301c140e0aab0f55856ac3b5617ab054d82b6c3fb608fb0ef582eec1356087b0bed85bac2afa310f0aa68a43c3bc20be104c087dc45a1e08550a90824847ccd2d0f8600872b4394208a11f334a43e12aa08349887c30044fa21795059082c74130208ed0ef082f243a31220f86008c6dc10ce14651afb8d8042ff61ffb055587aac15b608fb0e6d89f442f2a157d059082c74497a0a149afbc3004124627271b5d823ec29f61cfb055587aac2b5617fb0f0387b6c754e27d10bca82e8c164228e7147bc7784130130f78ae88744c66513f778600872b43f8a1e131b0085fec3ff60807060382aac3d5615ab0ed582dac1536085b056d87f6c137608fb0b7d8596c1356179b043d8726c2fb6157d04aa898dc3bc20be104c087d443f9a17d50e32823b415060b1d0e8e85c7412721c55046c854843f7131b78e5688a5c47ae1fc50f098d8042ff61ffb04038301c140e0aab0f55856ac3b5617ab05b582a6c10b61fdb0e5d826ec11f616fb0b2d826ac2f36087b0e4d85f6c2dd608cd0abe82554446e1fcd05f0898de2a321d190af487724760122378600826c42faa0c350e328299417c208ed0541826043ee21f510e8e85c7412720a31162348f5e180209b10e5689c9c6d7608fb0a7d873ec15f60aab0f55856ac3b56086b047582e6c2bb6093b0f9d85eec2ff6176b04f585a6c28b6083b0add8781c3db616bb0fad87ed4119a17251bcb852542b2a1c650532823b413023f971a2b8b15c3ee21e89177682a243b1a089d0b504b15e17c20c089a2bc248c3ea20be10e8c8a39c14722a4c9fcbc9a5c3ea225969bcbc3004572e301d042a4ae5e18023597134b8965c5b2f0b410fa84d65e12aa17d492cbc26c412461cad134b87dc43f9a08450b318e6724d2f092305f085f3451ce0ba2914bc26c4124614651c4b8a79c4e4d38978600826c43f8a36010bfd87fec100e0c07050382aac3d5615ab0ed585eac10b61fdb047d8596c1356179b043d85f6c2dd6157d04aa85f54106a1dcd0b7a87bd43bc21f71059c824e413021dc9046c823b4186215a90e8e87ee257cf0b5104c04cf9e155615ab0bfd873ec6bcf360113934979e3b921c8304f64a79e11f614fb057d82aac3d561dab047585fec3c0e1f5b1d5385c9417461645147382f843ee128e79dee8ad9c3d56089b0b4d8ec1a6ecf08930fe582f0a76cf1fa10b804ad9e12460b5b0a7d85c9413c6097c9ab3c2934174d25678600872942d4a083498b3c8a1c768d21678e49874ca7ccf1f2d04c44b99e180209b10e4885a4416e2159704f38d8042c7217fb05558216a70cf0a671b004a19e49420ba29833c3004136209230e82853247d4e1eab044d85a6c3a3209190fb087fe42bd20abd0e54825f454a208e89f53c746c29f608e90b8e825f2754f15cd10244aa9e395609ab0555856ac15363d3b0a4d8dc9a714f151b0e8d82aac3d561f1b0b4d8dc9e2bd209189393c24f42b6a177c9593c56d4664f1465049e8efb27a4f14dd056e853526a4f1eb10516854b4560e2c109893c73f42f6921278ea68bfe27c4f1eb10b5882ac42b2216090e384a89e13621f710a888e09a784f0c010fa08d09e3cc2221104c04e09e13621cab04758566c2f761f711e48823b4388a0abd042c4cf1e11fa14fd0ae14f71e160609ec96e3cb31c2cce156718ad8ca42538f08fb0a7d873ec15561eab0ad582e6c28b61dfb049c8208c3e8608d89663c9d1c6b0e22869263c26c4124615c50e22829143ee20ba30ee68ec824e8f35871da3c8d1c568f34db0ea94cd1e4a8e08ec91a3cb36c7a8f1f151423822526a8f15c90e8c4951e2f76087b0555856ac11f608071b00875f26c8f0b9b052d87ee410f208f90fac4891e2b921de10e8c4b11e3f7208d89a23c5b4438e124478a37829bc3cd92847840085ac415621e41051085c026f0f1fad04368b61c65220a2b0e89827cc650d2d8795438d61e2d6a1fa692c3c23ec29f60aab0f5582e6c2f76145b04768772439062e7c9543cb36c650f3cfb0fd348a1e57b615129e43c26c411d638dd1243c300439561f1b0acd8260413d220cc9783c7c6c2b3609e90fcc4ec1e2bd215189583c564438e13307840087ad47c753d078f58855a42a661d3304498724c3ee60b5304e2873c42d6136078ba0878624c0f28fb06004e81e3da217009503c744c640f09530b584881e500e24069e03c2e6c14b61f590edc4901e2cb21d491a4e4a01e3c661d330e898724c2a2637fb8fa982d4c65f53bfb850282b8415e133fb8fb882e8c3a86172d0ef14d7ee66f6080092fdc5e2c717629fb8e898712a63f717590aec487ee17960c2b0e8985a4c2a261f530ba98cbee2d623dfd05584f3ee2d6a1f650f8a4d3ee3ef21779042b4e3ee10ca1714947dc74843b5130fb8f5a89d6a41f70b050ea882ce25ef7080104a9820cc3c6616b119bdc55a412d21641123d4b5ee10020a2b0f15854ac3a2608930b498254c10661e330f8982b4c2d620ab10ab4825a42c823dfd123dc59641191387b9a6d87f2a50f7) (ReplayFast.packedGroup 6 0x82b0b898724c1866148b0e99875a411921ffd0eba5a7863b860bc305fe87ff48dc208c90eb4878cc2a661d130449828ac10965660a370c20cc18661d130b89828ac3f165660a970cd80496c162e1be708bae417957ce18ee182f0c17fa1e6d0e258592c3a2608930bc59d982b1c31d332fb08724c17fa082b05e1583862ad265a10b0e894eabec31e330e998744c39260a2b04158228c2b061dc2adb0c281c7d216b618f5a85eb296c32b011f485cd863e36159b126e58d8639560bab055585eac11f61c7b158085df2aac343a10eb4855a4169246610e8985e2c179633c70ee182f0c3cda0bfd0b258224cecc31e2b2b30c228c2ec615aca330c20043ffe151305f98782c1516158b0e258732c2e021e6d0b108308410421e29047e853f439fa1d2319e3822f42e1a17cb0fe585c4c11261cf30a458212c3aea5ba10b2a85e947d02171eadd0c7ac42f5a15ad2be082ad42b620b2ca1d0c78cc3a661d130e498712c105633c70f3659686e5420800a2d0c200412a61e3317bd90284156216b10eb4879b4184216413750c252c2e021693054955a863c661d330e898724c2a261f5305a98afaae5431d690ab482d2485430b290b805f286143a1714ae50c744c11261c4b0a9987f2cc9431e6d2f90855a2f143376704255628617960c2b0e8985a4c2a261f5325105028617962f7b2f90c58743b856f2198de856b29e4329fb0bc55dc86ba421d1304a982f2c678e1e6d0b258252c11261693219058c863ffe3842a190c534c15262beaae90c544c3ea61c4b15f5879b42ea633c70b49830aab243158b0ec58744c2e26095305898234c57d57e21a4108744c2a261f530e258afaccc431e6d05a98859c69395a21b91087ac2d4430b910b58528862ea62beab910c7d4c5f8262218515852ac29c608a2ae10c26c4395a17d5041a87fc43f9964218eeb85b9c51a178218ec28228ab04314a70b2c8229a90431fff1b895c0862bb617db0555876ac11f60c0712865bf06288a0ba2a7e0c8ef469f60bf6abe0c2f2c2f961d130b8982c2c38a6148b1893859442ee963c18600872b4164217e50466829529b830c010aac87414a3820a490f2487adc176e0a77122f82462a3832aff19ff8299c180269412ba082a942d4a1fe70b3787204493e674105f08e1fcc1820aab0bfd8d8044e4e14fb0e7d87aac2b56176b041d856ec38d61edb3c80821542cc21f51133f58306395a1fdb04dd823ec2faa27270f0987f32ae831d273da059d0610b6285f0a2d5ed06da822727048982494164a1d6718db8fdda868309230b7e857f412716d418600823ec29f60aab0f55872ac2d36224704c05a506180216810f4087c04b30214790f12824943b8a16f913938d62411f614fb0e7d82aac3d5615ab0475857ac2bb617bb041d856ec2cf61edb322082f84521d644184d88248c395a1f7104aa85f54c0821ca30fe65810618027101042a8b2243d421521049082624185a0b670409856b42f16084b0e898224c2a261f530ea985c9c2b4e1ea70f838549c38ce458184339e60657d60b26acc0d4a044e4e091305928759c6c0217fb04038301c155615ab0ed582b6c3fb609bb053d821ec2fb6710118db85e52a50309b10491823ec29f61cfb057d82aac3d5615ab0ed5823ac17360a5b0aed85eec2ff6176b0a2d820ec2b76167b0f6d85aec3eb643010b7e857f439460939298082f8417e21634a980c72b43f9a3596a180c30046c0266013880821542a420955041a82f84f40179018491872b4106a56010bea5c40612461cad0ff2823b412aa1dc9041a85f5413da560185f09c002cc0317251fcb8d65af4030c010491872b42f8a1f513a0082c8415420955052a85f54e0025000ba00c300410aa17950e90940046b2e09230e569c0062cc61fcca800c72b4167209390ee48236411da1fb914e385b0c119933ff8491872b413ba15dd0ad182a8c437614fb0f5585a6c107615bb0a8c85f5417c21fcc957fc51d43cce0c0118af8778417c20a671ddf82a942d4a166f0f408e1fc56fe0adb19f387b6a56ff08550bca8e9fc155617fb1b0089c9c29f61cfb0f55856ac28b6083b0e35889fa4cff14c9059c4e9fe28d6085b0fed889fe2cc217d50a6485bd43dea0b389c3fc249415f227270e7d856ac38d61edb0b3082152777f3e3f0f12824943b8a2727047d853ec39f60aab0f55856ac395608eb0af585eec12f617fb0b3d8781c3db63aa712f38759c12460ba304768749c180209b104c087dc4180209230e5e87f9410aa152104908748413120ae30e4e4a4fe16160a8b05da82c327c7f1d670600826c4124621df047d853ec39f60aab0f55856ac395608eb05cd8576c2ff609070a2d820ec3c0e1edb1b008ea9c17461d2704c087dc46b9e1645114b82224779d21df8600826c44e4e157d05928d8042ff60807060382aac2b561dab054d8216c15b61fdb04d5821ec2fb609550bea8a57c392216911733824e43b9216f512afc23b4163a179494afc8a5c621d315f84d88248c78be16cd0f8b85ebc2abe33270489824947e5d3c5f924f8867c2b2e2f9e922fc2a6c2d36285f855587aac2ff614fb1af34be7e4b3e0aab0fed823ec106a27271b008301c12aa1dab0bed4967e2bb617fb1b008c67e12aa2fdc90cfc3004603e2f1f049289c9c11f614fb055587aac3956169b1aa382602493f0c010b52859bc4ace2fdd1ff687f6a5e3f0c011c8f874642b9209810e55826ac7a3f0aab0ad587f6c17b6290e9c8fc300412460a9b0b4d87a6c15561eab0ad5872ac2ff614fb0e2d826044e4e0b510ae48d8042dfa0b38980fc30043d0233ef14f78c7bc712e36011a508d73a67df09230b7e87bf413fa15fd0f518dbbc53df092518f7c9c9c41a22fdc9f77c2aac2bb609549b77ccdbc4e4e1fc5059289dbc15561f1b14d7824e451de2b6f0a8c4a3be2d36099b0f5585eac2db60a3b19d749dbe10b63baf049c4adbe62de15e899b7c53ec39f61eab0ad58516c10761edb19d7824e262df0c010e56855f4133229af049c875447b5e2caf1dd782aac2bd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c4916d687f5ac6535d29059350ca611f637dd3264574a6478a08a6b694c3004136250290e4887a443ae20b710a438539c132e167105cb8ca444b9a174d0515854ac3a26169304a982b4c945216f90fb38cbec13cd4a298491872b4bb620b7d0bbe8d6b413f615fb055587aac2f7617fb0b9d856ec7d22306d0efa8798c105950298ab396f22c05329112ed882df46b5a09fb05fd82aac3b5614db0bdd8276ca9115bc99948892344b9a0a2b0b15878ac1256152b0e8985c4c11261c930b498254c2b66168b0b858592c11660ad305da8221cf59141c984fd82fec15561dab0a6d85eec13b61c5514649e222f5931f07386456b2612460b7d0bbe874f43bba0a99305882e1c2b0e16bd0f1e828f47e360ba2b264c23ec39f60aab0ad585eec3db66148b864d8d24b6920b66b064c20043d6232fb055885ac4149e08f90e6787b4415a22b070b8056d263df216f915de9cd26164e5349997d82a9ac6935c8905048299c929217bb0555823ec13f60b7d102285d34134e35acb4a4c2aa439d14949a0a488112e293158104a8545262da20ab0b0a4cce44180141498ba69592416fa5c491a108facc395556498e7d976c42b561dfb0b118eca4564209830f27828bc17a27c498f1682c32b89309b1049182df42efa342104fd857ec3bf60bfb055587aac2b561dab047582e6c14b6155b0a6d824ec3e761dbb0bbd85fec2ed60a1b0a2d85cec16f61feb0bad8276ca91250891b888ac4460da23011a4087dc4a31214a304f1854f439da2faca8c4c300412461cad05d1852b43d7a1e63041e874742e3a0b1d12ad826043f921521107d856343eb208750bdc9e022b9131eb10e38823c414ce5888aa44c715469c224513c44c2c7414295889ac0482d9c2e9a09a720445422628ca0c3d12af50226136209232ed882df42efa35ad04fd857ec3bf60bfb055587aac2b561dab047582e6c2ab6093b0f9d85eec2ef617fb0bb58286c28b6173b0bad8276c3ee223011a408c1b417461ebd1cec8258c3cc61d1d0b8e82c745dda17950e2a879946e061fc92e0485c946c8e08893a0457026136208450f449d02611b2158d0f1c821d4f0133c2d0efa56026124609a30a519f7c4bfe20b66b004c30042d921ec9124857fc62e9a5db11b8182df42efa1cbd1ad6827ec17f60aab0ed585eec13b608ed0e7682952fbe30c0104d8872b4577a08a7387882894408a174d2ed882df42efa16bd0e5e8d6b413f615fb05fd82aac3d561dab047582e6c2f7617fb0bb58516c2e7615bb04ed87dc460da4b61047688c049d62082d0e7682bb411b21ff5052a878e416821750b878d75c42dd20b6704d885d34bb620b7d0e9e85af46b5a09fb0555823ac2f7617fb0fb888c049d6217f70ffb858a429315d7184d88248c3bd267d13f3882d9c2e9a29112ed882df413c635ad3438827ec5bc21f70bf38c2004124617fb040382aac2b5608fb04fd821ec16fa177d0e9e8738c2d7a1cbd0476853b43cda4821041187fb41692148f044f85c0414221698b438d56c416ce174d2758976c416fa35ad04fd857ec3bf60aab0f55856ac173617bb0a2d8256c2eb608d9183685c94390a72d12410576c6598221c918b08951aeb630bed0f36556c62d7a0b7d047d873ec155615ab0bdd96f443bf61e6d399894f4417da2dbb044f53ac61686162304fd857ec3bf60aab0f55856ac3c360a5b0f9d85eec120e0b7b0e7d9a0c47d22177d1a94854f2c963174d1926512c62ff608070555856ac11f6087b1da085df2c16308010f588558416c21fe8b798c28ac3c561d130449878cc2c9667d10ab482e1c966309290f365ccc611f61cfb0555856ac2bd61e1b052d87cec2f7617fb0483877eca7a2145f0b9685534158616311b90899143bc615991b235b8c63c361f3b04839a0c2ac6308010f5882f2c18561d130b498544c3ea617530e3885ac415625c318ac88e642d8631e330e998744c39261c4b04159e0c63b86583185c1879b2d063172d0b1889912e06315ad0ee1830b413061de2bfe8c20043ad2156905a4824a43c5274d0b3e8c7c4c2a66164b326856f46124617fb31e890744174553d18ba688482c7a309b10491823ac3c361f1b0acd85fec120e1f7104f482e8c2d7a20cd0fcc82ea42d12089d0ef1507462d7a73610555823ec16fa2b010fdd821ec3d5615ab0ecd8526c13d254d0b968c20041802154905a4854e42e020b510ae082602e9a36ea10f36553462d7a0b98b268d96843cd944d1acc89f644a02208010f589894416021db1392895544ca221d130ab98712c145614ab0f36963842ad2161d0e948307412521dc30fe58224c3ee653910a71824b43c2d5551a7288744c3c660bcb0ab48770c1786161d0fb182ff43cda08a30b258224c3c554e518ab98712c3cda58e10ab4874a4125217850471856b2e4a3178b2e508212ac4a315a735c850946a0a215ad22288770c2ec608a31c248e5341455445185e587f2c3a260893159d87dcc7f1150518f5885e2c28961d130b4987d4c11e677919fc4871c2af231eb10e8482e147b1a15acadc8c58f42ac56b91b170963843e0e60e0a9c8c228c2f0a090504e25f64614da166d041387a5c10da43a13b90875a43a925560acc8dc0442ace08010f5892a443e2214910f009a7842f96082b0b898724c1866148b0e99875a44bd61774a548c20043d624d110e8085804176269e105e585f2c3f96082b0e8985c4c11261c930ab982c2c38960a2b06198522c3ee6084b0e99875a42ad225eb0ad6879b43a52092904649744411c6162d04e28b1443db21774ae88c228c2f0a3e4ca688daf8492221d133288c78cc179615690ee185874f9c149118a8982c2c14565e1105e19a04447755e11840085f2c3f96082b0b898224c3926148b0425874cc2b5a1d690ab4970442e020b293170570461002164104a082dd411ea17b505fe8be02f02317492150879b2d0231dc30ac19f382e02308772808caef43c6615330e998744c11261c9305158212c10561dc305e182ff4acc16be1840087c94294a1c6f04809a7842f96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1d04a085c528c0b159d22689c944cff2156920029b014165262f90f368a7ec29e56c058400967e42e02151305498744c2d2614f305e58252c10ca1dc33e50879b2800b09f30ef98744c39261c4b041595fe6be421e6cb3fcc7ac43c6615330e9990e843a2608930e4997d842b161f7304158548c17866c312afcc218c138a15ad0e8482cb2b3f37ef90eb4874cc87421c930b0e820ac3b857ef98400825042e2a1e1d0f368712c14961d130b8982f2c3de61dc30ef285834de4162f98400828042c4238faae7cd78e410016cf984009fde43e4a08a505d787ebc38de58f98e8a827cc2be670f98e898224c145640f984258ebb2fef317270ab39eee2def367790f5853de63a9a7338bbbcc5c4c2aa60ab0b3bcc7d4c15164d790e3856de62b561dfab5bcc5d94145a150cb9bcd8a642d61537984008544c1516170104e8873942e194d798b689f122eaf30b910bba555e63c4641190b11515e616f2727924bc8af6c94f1497985a2823146522248d0515878ac3a26089304f98592c8cf1567991f08d91accf31e590e53519e6c47215690f8a9a9e63c3a1e6ca53cc28ac75d97279840085e2c10961d1304498544c389615330af9988e4112a5fb90eb4825042e016879b5dc99ce4de72178b14fd936e280f31d4918915fee679aa080aafdcc20042a6615f30ab4858843e2967b98ea6873e4e6717bb98b3398ae43f4d6bb9bb5c988e49b723aed34dc828ac2b4a1d1304f9822529b73178b04258744c112615130af9966e6660e1e6cb4dcc200475da0a2b0f158744c11261e3304f987c4c8d721700bb5cc592c77b60893184e51ae610021f150572858842ad20ac5295ccef6c3cd962b9a25c9bce475da0a2b0f158744c112609f30b25942e28973178b04258744c11261c4b0af9942e6c47260b99e7d879b281731f8b0b898202c39a96f398f5887334135977399f138d49c7a6167398f588733438be09ad2790988e296730bb50a865cce6bb62799905be948e47d217d3985a6924e42ff644b1055585d0c7bc16539840989124138a294d0e255a4e659ba0adaa49cc2d34f3322ca1108692d8282730bab170098762bc730ab10b58830842c821700ab1cc254c13e63d46a31cc5e2c8472084aad1cde664bb620b7d1180948e64bda35acb11cc26743cd942398e898224c2a261d53281c530e616ce0b4d0ab39ef62c8731eb10a8987c4c3a26089304a98534cabb15039840085ac415621f911cc857f6611f61cfb0555856ac2f760b1b23eccdc44e5b17bd98f588973465220a2b0a958744c2d2609530569916043e6e17970a5b957662d620ab10b689e76617221c70acecc248c3a0617c305d1872f4393961d98e55826ac155615ab047d8201c7d2176d9b9348a384155617fb1f48873ec2b560b1b396ccad84c0120ae8b16cc300438ca09c93d0c82152d9b32d0d060053366156a0a2d04d65536613da154924105136610021eb129cc93d64fab21f110bd88225c3d2e329105158a81c2ecd4f598f58821c42b8e08270a638789c652216f905158721c3f0e1d1304288c81afab31eb122ac857e4146e1e2f0f9795ba4395d4559b4ac859dc3df24a98b4acd59643f5a14df0b4f8535c39f21ef90b7c85d3c3dee7c590fc75596690b21cf90f7c85be4c9326a99043687a7c2dae1df70a279f16610a228070b589316696d2214d04a955166180208fb0e7d82aac2b561cab2bcc5216613be09d712e68ca441456152b0e8985a4c12a60ad3306455e662f761edb052a8715438ca0a65047687f941301539985b39ec64a132088734cc85c44290e14e70ef38525c132e5e98bcccd2864124559998b1e88502d33337110f5392a643e0e15270ab38599cbd3325cd1948828ac2a561d130b498254c15a64580ad4ccafac10cd6a9992e690a62953309b7043b8923457796299955182f62853332910515854ac3a26169304a982b4ce69164998e478233c169e0a5704288ca4446a216b0a84cc72ac17566361055585eac11f609fb0e3d82df43c465e190b115ec66b43209f90b238579c2c6e152f0a57830bc652225cd0515854ac3a26169304a982b4c57d61e56ac8cc788c2c4667e90f6d856ac39f6411985be85df4bc331d1d1b755b8662e02158104c05d86618022b61057485b24f4330aa104c05686612464419250cc5eec10f60aab0ad5823ec13f6080705be85df43c46162305318850288334be9055585fecbfd21dfb05fd856ac3b561cfb04ed88d82bfd31e230b1189f04cfd230cd05be59fa614aa5de90e2a5efa612461e2326f48588a97d30adb04fd8295438aa1e230b11977a62dda1f1d0476537a62e061d031d10557a612460b430fa18e482f3d31d492410567a628ea5ee920f4527a66e065669055585eecfdd141e98fff8259afdd32bd130a457ba62b4e76e8b774cdc0c3df26028bb74c7a9cd6d156e98f7c875dc39f216f90b2b8593c151e50e92c748254c16a61d130e49879cc38961d3336b4879b489d30bed0ff6872e2b1d308010b5882ac42f223a06a874c544c16260a930e8985c4c2d261e3304b98252c3cda1d290ab482fb439716b698b33915a296d31fff36b4876743a961f4b0e898724c6ff56d698400855a43ad215290ba485c028ad308010f589b9a43e2208910f4b8ca4414561d1304a9872c42ecd6e69b69487a84b8d20b66ab34c30042a360adb0e748295438aa0aa11ec85c9a639560bab055585eac38f628e0ae34c5d3414ce08010f589dea412c21d6105b08521c2c8e082721948ca441456162b0e8985c4c296615b32d645dea61362092333548251c17ce16370a57855c42d4625cd2194976a43df26da8aed4dd6a4db530b7711e28795aeb530b7d0bbe9a6a415561cab0bdd97122d3530c010a8d82b6c3af60ae90e7489f4438aa0aed0b8e82a846202153cb354c3004c5525db105be8d6b483920a810b40980a2c5531cf90f7c85be49e52166d047e853f415fa16d70efb8513c119e23c50a8982c4c3a2617130a39825cc3bb208690e5c53ca61002329112e6828ac3a2614730b6598ca41092) (ReplayFast.packedGroup 6 0x57553cea87ea412f21ea70f838549c2cce1c670ab382e9cb0422c8916ad986529bab1ee136425d7562c9a6cf932eac5ad43d6a16eebceac559c3d4e1f070a938229c2cce1c670ad385c9c174e14a70eac9e664e6725db10bbe82df42f4e35ad0f5a827ec2bf60bfb055587aac3b5617fb050d85c6c69021ca70e2c9c3543d422c89286a82c9ae1ab60d5104e543562af240d4b06acab844d9940d58b2698254beab17ad114393d562f1677c5042555d56164e0b890abc93e542ace1f0721aa8229c110e1d5924f450d563f521ea70b3396084caaa15270e3398652caab084d04d88248c38ce08870a538519c78424a553ccc9e29416fa2b210538827ec81120aab0a5185af42ff64eb120425295618020bc5061287964ccf22e8d0b538230c2c4609fb05fd82aac3b561e1b0bdd8f01c14d609db1324874844c0e166105f2879942f294f958f509686428b21d59333c957943d4e1f070a938229c2cce1c670ab38569c2e4e0c0530ca88f144b9a3749042685a142f7614670b5382aac11863de0b0cac7ac4e12a1ea1344a82c9cb43266792af28569c2e4e0c050ea488f144b9a15130f898524c2d0a15850e898224c392614730a69821cc38e217590ec885762d12b0ba7043082c9ae12b7b1522d282e9ac12b0b4504628ca444b9a0a2b0a958744c2d260953238ac2b4c65f57b15859385c9c862a55e50ad38881c898963158bc885c02862b79992ed885df416fa35ad04fd82aac2ff634810e53826c4124608870a53971245d1a0a710b539022429464eb0a70ac72d475d97615840087ac4d34a63a50b0a9ef9438e21f5304698534c39a61d130b898224c392609530f19856cc3e26164b045982ac4b88a43a527c28590496621668a00ac5564b4717fe5860087294154a1e8f0bca87c0c13b631490f115ef961002158532f285e44500e7fc50b0287b646ea216690f1485c04e28a1512aaf2c5564294d65e5bcf29879483d179e584d88248c3bf217f90b4787c0c429161e58f5895b943a2609530bc582ac4121215acab72c20043d6215130599826cc3c161c4b0ae5828ac29565ba50ac0879042c82084123d285344121216090b689cd94feca40e50e9e93594c1cb15b50bd35039696621698bfb2c248c2dfa15fd0ab68713c88ca1e2330d2874142bf61fc90f558286ae6cb636512468d172c6cb08052232971943a7a756526b2dc194a2c975658e5a82eb43f4e1f8b15ba85c4c1146080b0a3185b52a2cb0a6706009de94178a1da704438749c154e14670b538c93440223d9d04618260417f656790bf2876ac3a423bd0ae32c5a64153209290b748790c120a5a20a232c248c2dfa1c4f21a08b9243c457065849185b742f3e1f4f0f3e8230c39f65b790b115de9616fa3c210ed7976c28f4b662105585ee963caa0ad4add2c200412a217010e2987344eef163a5bcd282e9a874b08010bc885c043c521fc10b348ad6c3a9271a4a2d2cd61cd9f179a59ac3915e2b34b4b311e465a6962c5216852f525c6962dd21ded0e4c586963e061e231724854e2bd4b080129528744c28a609530f1982dcc2d62166904e287b642c820950a952c7ac43ea617b30f39871c415a22e4505ac8a01cdb8a1cd90b345e296f33221c92e245a296100226b10ac8876442e021e2916de5fc963d62162d0f168228c38e23c5105c882d5411e97b258a828f1442eaa0af0a592d0c94e64b0ab50fd354c962c961fcb2e9250c9670f63bdb2e92c912417856d25a26887a74ee41752584d58f46c6d756525860087294154a0854ac92c2ed42e1969258f5a9a1e2924b090505ee8718aa24b1da11db3584963ffe662505e18770c17fa74253b12c712c145669c4b312c7ffc3f9608930e858212c88494a258b2589124cfa152258e258744c8b4142258fff82e24f04a24490e259d0963a26150b0bc591096136a17acbc12d5914ffa158258600876e4177214a10ed4540962e820980b012c7dc429420988bfe2c27144b9a0b730fb99df163a2608930fa98754c65f57bc58ba087f22b78b09b10ae2821142ac617cd0fb858f163b860bc33ee2c5ff4d3895dc58b1e99912db8b1685296253716185665c50b4985d4acb8b51492b1851716918a76d8bce2c244c16ba0822b4e2c228c2b061e6cb8e2c5a743cd951c58fe597b1411261d89186857b163d620bcb0fe58744c11261f530fb98d6847f815ac58f60830a2d58b1fdb3862820eae58b0b830ee154b16138a25cd0fb98f024b1d15cc584748b22428f20af9059382a9c898b4f050f365e31618021f210490853a2918b1c5d2ba25c31615561eab0a7d85eec2ff636010ebe85df42a3a574584ae823b2ce8b1d330e49820ac3b86178321d052d16a88a0922b9a2c758c114553458491853ac2dd61eab0bd58541c140e1de305d1555162b521fb8b2a2d85143d6145458f5887d4c17a60b090e38525163ea671458e8985e2c2b5961458b16878b46bc17e458e38878b42b596e45848982d9a9c8b16b104c882ce2ac8b725133fc599162e0a3aa6a322d9f44948a1e6d3f0282322948b080118ad85d24854162458b25988e4cfa17c45860282712b88b09530f19855a4b9f21d68aa22c584c18260ba2a222c55243a3178458f58874242b596845840087ac43c121c710ac8856b42e0208e304e882cb29f0b145304a98d6f2af0b0923061e858f464797b8585a18778ab70b1eb10fff87524180a2e8d3642856c4e30a62390e258792c3a261c930a398232ce50a08730bee87e8c4a9971858f5899f44ffa243050449878cc12662b4d05598744c2e261fa3040c85ecc38e614f118fd5ca163c6614b305b9859a480f2171904e25b2163d627885311c99f44ffa2089329825e2163d621c4b0b258744c11260b730a698ff02810b1ca7174685a9abe0b1ca70b4285a9a9e0b1c4b0b258252c3a2608930b498254c29a60a93197d5cc163c0a0af0a982c534c5f82248ca182c7ac4cfa26f3104498228c29a61f730ec29de428a0b1cab05d582aac2f5608fb0e3d823b42cba0c3d0bbe5f81610021d330ef9855a43ad2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b05fd826041046156505a18c20413d9551d84009cfb43d4217a10ad085c042a260b130f898524c15261d130b898224c392616930bc585a2c3c561f0b04a58ca449c2a0bb5393485eb43d6a16b50f0a9007439f615ab058d877ec39d27fed158e82c0c104609830b86857443a9d401d9f4885bbaffdb0c010b5482aa4d9b208ed04c082ba42aca1d1b0f55859ec86da16eeb9f6d23b46b0e49ecb1f6c30042a361d1b0b8d82aac3d561dab0e558516c17f60981041182d4448f949eda97687e9ae3db080111438b36c156216b123b6827443ea617010e89879042f161d150f0682eb2d5db1f030f649cbb668520822a976c28b42eca0bad0bc58212c3a260893058582a2c2be6311105da9ade417da1f14a476c2d14118a0ac50b628ca444b9a0a2b0a958744c2d260953056991db61562786d0b5856db665220a2b0e8985e2c99b1536d845487e141731436d861e8f71afadb16790ae882ac2dadb24ad0f118588c2e861d4324b68b944594224a10a8d525b6124617bb0fdd821ec15561eab0ad58546c11f61f7b04038a80417460a631fa4569b615c2271cb536c2e0c5b754a6d8bc693362e4db24493250549b63dc27304b136c20043ffe0c4105a48ed72d8db0801122499d143ad215690b208c8caf0db08010f5894524b8621c70b836c2004b05a248d12e6976b43a2609530a3982dcced5a09c50bc88ca442e02162b0a9485c4c2cd22b5b04b982b6489d15dad8400879cc145632913fe2827142ee61f730b898224c38e61d533b5685e443a6217010a94859a415b214b8bb56c200411621ed10b8085d242cd21f390aec52ab610021f5304698534c3a26171304498254c3c6609730f899bcb4c64248210ff682fb42e9217010f68822c415b20ab8bf96c22c477f63a06b796c55a4e05a6d68bb96c7ac42d0a16291746960b42ad20a050b02878cc3a261f530599826cc3ce60a2b0e3885ba411460ad10a4c82d8c2d71592d97fc8ac82d25b1cbd2496c208c2e0608eca896c9d6c2add612d8bd682d1464357e2d8e5689b743b696e2d85a882ce29c5b09230e5685c14dd9a0ba30ade872f411da1db50f6489a32a45b1e230b1185c0c4e817c2d860085d043a821d18a616c2a6c2d360aab0f5585fec2bf62ca0ac16c92344b9a6d68a416c230cb049702d8549874a42d26094b0f365ff363e820980afe6d534417456fcd8ae68540cb72177cd84d885914288a327ca3e6c26c412465dcd0ae282914388a0ba30fb88540c3c7a3608aee6c26c4124617250f8282214cb9b1f7112b182e8af39b09230f81987342e4a6ecd0b828da72c39b09b10ae28a5f2fd9b2b9d05a887fd2dd9b09b1049185c94160a170519fd51b361246097d061e858f411da0ba30ba1829143bc62f07106685cb43a214ccd97d687dc2e99b1cab04d588044155615ab0a4f827ec100e2ca0b866c300439d20ae90e54852a475215f4d86009ed3412fa2b4b049e8b3f47db60980bda6c248c2b7a16bd126382e8c4bba15cd1aee50d36145a176505d68aa042e694d4d8f5087c1caa9b08012d2687a9c2cce1c670ab38569c2e4e0ba70593859342b4217a10b808544c3e261d13044985e2c3c564e14ad26c56d43d4e16670e338559c2b4e172704d387e9c4022630d045382c9cf51a15bd3ac6892b43c7a1e230b118e1343e0609830bdd8bfe4154e0aab0a33855e42a363bcd0e748a80415520a290e5385a9c2d0a15d1384685ae46522232904b95d6361802588d055585eec57a2384d0afd82fec3d561dab0b9d82dec2e360ae918f082bb41302153d05608799454417a8d86008a70457a221c91c26825f42bf60bfb289a87aac3b5616650581859ec2e3609ed18f08aa42b11b09fb29da8540c3c45708d9256878f42c46384d04c185eec5ff20aab0a338546c779a084d0e7482aa42f5a0a290b538c3dc2f15630d8fd490c3612460b2705bc88f142a260b130f898744c2e2608930a5985e2c12e61dcb0f99878ac9c2a3291042682cc42e62146735da8bfe457a22ac91590827ec2bf61dfb055587aac2b56086b0fb58786c3e360b9b052d8556c3e761dbb04bd85dec2ff60907050d85a6c28b6173b0add859ec16f61e070bad878ec8dea1d450fa29608414b21c6905348729ce3ea15bd0f1e828f4174608ed0eb1857b417ca374104d48290c2d7216a6b8fac248c12fa306d0b5e82af4174608ed0bd18eb343b922b8d055351bd612467775058c87ba4f9ea097d0b5e98bd6174642f58bd18dd72f9eb09230eee856f489ea1e3d05d18291455a144f58a53901e4154e1f033fba82d443cca3a83151090ed2feeb24871e43857143f0a227cbbbac84e4394d5775a91a9ced43d4e1f070a938599c38ce15670ad385c9c14ce09a7399c85e9c164e0b893cba87a84b4326894bcbad38d4174e51752d0c525d618021d411b03545d694ea09b10ab88573cb4ea0aab0bdd9712415f61dab040d87d6c56215a758bf58756c56214a75ad1c9e664e6725db115e885df416fa35ad04fd857ec15561eab0bfd85cec2b760b7b18369d6d4180209b10491872b4f14a0a7120448528c2a7a082d0e768d4a44ab63decb5dac23ecd06a1cfab9dac299cfb6953b58a8d875ec6f9943b58576854f2fb6b4b3504538dc44134e75b58600826c412467999399c976c42efa0b7d1ad6827ec2bf61dfb055587aac2b5608eb0af582e6c14b6093b0f9d85dec2ff6176b0a2d8236c2e7615bb0b3d85d6c3c76306d1a40928d4154e6a3504c082c8455da09210a9082e8c3d7a1e631cec874743aca2a2104fa8754410ea1f710ac687a2411123d80a59ac269cb47279992ed885df416fa35ad04fd857ec17f60aab0f55876ac2ff60a1b0b8d8229ce5b270d4a89acd08411da0bfb0b8e876ac2e361ce8a71ac59343d6a5635b4929dae42d8a62392d1ad36e42f596a359bad83002946b14d905339bf52a46b1cab05d582aac2f5608fb04fd871ec5a5174358e5582eac155617ab04fd871ec564168358555856ac2f761dfb1590580d6100262390eb49e0442ad16fd5a00a880443a4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63ed057495cf416a20b39042d8716c155615ab0f8d87a6c2bd24974b1d1dea8cdb461467247699cf2db47080d0ea68849ce99a2b2104fd857ec15561eab05cd8516ccd7a52c319489825414560aa70e8987c0c3a0a095310579908af5474723247698254d6861467055393de43a9a3c2110938ab24a45a74cd04fd857ec3bf60bfb055587aac2b561dab05cd87cec2ff609070a2d859ec3c0e175b0f1d85c6cac454723914399cf4b286146727bc875347842212715649d334564209fb0afd877ec17f60aab0f55856ac3b560b9b0f9d85fec120e145b0b3d8781c2eb61e3b0b8d9930cac470c0104d88248c3e0672d92ee282e8c3a866823321182d443aa209810fb882c842a42172d0ac65908e167209393004990f411b168238512857149c5970238600826c42d8a14c5114399cf428ce1d4d1e108849c559257753a668ac8413f615fb0efd82fec15561eab0ad5876ac12d61f1b0acd82e6c2bb617fb0483879ac28b6095b041d8781c2eb61e3b0b8d94b0c13d259430a5387164394e70cd236697d34fc5a1d410bf885f82a58717ad042593d5411260aa70ea987c0c3a0a14c927225930e154e4f550bd65e30ed9f208a6ac61c2a7416ba08a70b9382de46f0e2dc6a061c248c3e7617fb174e82e8a9e87173b05fa5dd0e2bf63649059c59d0e114625cd05158744cac716b43845382d743df217270e568599c91da60950a3382a9c3a9a212729168856caee979438ab39650e100252030a3c85514b88609f90b238579c2c6e16cf0b17854bc2b9e0bcf0f2b8203c3d6a15793b5c99af4f88662438bd0856842e017c43b0be87f3ab8870c013ec187e24149216490b438239c3c6e15370b5b876dc3a6e1f97059b855e42cf20b793efe87ad4106e1dd73b5c99af43e060b5d04749b40c2e36290d0ed582fecf3897d83ab019d80c174e1eb122c185ec43f6254bca2c1c2c9c2af2167905bc99a0c290e14e70ef385f9c2e2e14970f738585ced72617d048b59a0e3e0e1c670ed39b20c3d0e1e470aa38771c3b0e17473b5c985f4118d6c83845382d742b4e1ea70bd385c9c2cce0aa70b539dae4cd7a1f03321e82aa42d524f0336818519a9e070c010ea68230c424e0c23192688044c01208ed0afd9dc7413021eab1e139a8d458416d038bd68b36c9b72178b04258744c11260b0b05da9040c2b4a51038e8a9840e2fda1e6ca081c20042e0253790e7282fb4622176039ac3944b2ac07152705d399754940616c726de8235a94071f070f539c6f2a40708010f589100c3e2208910bb38285c102e1cb10f5a8ad1a88071c6704009aff428da1c6d0a6e8737415ba1f230ae387dbc29ae0a0f05f787ad4b6fa17a10ad088a1c2e016bfd8f8385e9c3d4e5dfd3efe89d6ce3797dfd8f5a9c6f2bbfb17272afe5b7f62cb21668a6fec78cce1f21532aafec2c9c100271fd0f9282294155e1eb5125d5c7f6294e1fa7055a9dae4c4fa0ba6af7ec230c17716efdb3fc993429dfb09530f1985b2c179616b10558933f44892094b278285a4c1526684504e2824143c064b24a67ec75a4178609d922d0593f6100217ad0bc587e2c10961d130b898224c3ea61c530e798202c3d961d53197d85ac4bb7a2bfd0b70890d2b6fb22870a8f8af6c100216530fa98782ccafa17010ad285b84ee727fb91e93595f63d6208e50f9a82cd42a121c710f70902e42f59617d8bd685e2c3f164db90e8985c4c14561ecb0595879b42c060bed0ef692494e4fb08a3049698882c4fb22870bd685e2c3f16084b26dc8744c2e2608930fa98782c14561ecb05958754c2be60ab1197d820043cda16030fb2877b43a2a15a50b8087f04924a3ea10a5a52ef6125a14e2b9dec9a8c396153bd840085c0457fa0bc10e58576f617ba7625245e536f610020b17055b82ebcde720b6f0bc585e842b42314cb8dec2c9c2b4e08010b938599c2ace0ba70bd085684ad7b1701335ec544c3e267abd8e898224c2f161e2b1d765caf63ef20b66a95ec5e2c10961d13044987d4c3aa65348a65ede2f43f9574bd85d7942f2a97b1e97231e592f6290a3608a25ec54ccf17b08930425881142f5948bd8ae18cf1c3c0550bd858b82adc38be1e5f0eaf9bce416de25fb0af755cf6684e0c00b39ecad1ce3d9473d8600826c41246151b058d82aac2b56096b0acd8296c2f76175b0e7d823b4157a097d29b6821643c7a161905d185c9439861f090fdc85c843a215e3dbb1e9fa74c1ba663cbb1ecc934171a663d8e33990f28c7b08010f5887c44112208970bb3852c4c47b0953211edc3e43aa57c3d8ba68dc0c52225a190ada9d634f519643d8f838569c2e4e15270b338559c164e73dd0bfd8201c649a64b10555856ac3a9a0ba70a8d827ec10f6146704749abb483b973ddbf4e95d748bba174d1b818a444b4321e233d46892b42b6a758ca2eec2e9c164e4edd0e74823a4e5ba1ec90a3390776154e48ed15a3855e4e3d94edd8a8d85c6c15561dab0bdd82fec104608c32a8e8519ae5bb0c010ea689a741186201104fd82fec15561dab05cd8296c2e3608e90ba087b2413021f590a9085ee2c1bb0b8d0f1182fec3b56171b0e748dc0c5eb5575da9ae873a42a36171b0555876ac2f760bfb397654d766e067d5d055591172fabb0c0104d88248c395608eb05cd8296c2f76097b047687d0cf38a15fb05fd87aac3b561e6b04f58781c2e3608e90ba082604164215210e4e8d91c2f721cbd0ae285f14108a1f59041c82e8cdf9a1f710a6482f3440e1445d86008248c1836151b0b1d823ec13f6160704748208c2e821f4305a1823b417461fbb043d851ec38f61eab0ad5876ac2f561d9b0b2d87dec39d6149b0fcd82eac13021521384e85324bb8a09e920ce872b43b6a1ebd05be506763f0a355abf4ec300412461f030a8182c0c17460b430a228f01c1556146b0a8d873a411d237030ba08798418020b210a9087ee42cb61e5b0f55876ac3f76157b18368de02e13b09b10fac830a42b721e3d044282114453a1562bb8ec300412460ae90a8d8746c2e360aab0f55876ac3956) (ReplayFast.packedGroup 6 0x2fdd0b7c824f4108e624b0ec35c92e3ab21ef927bc5892e3f526c4b3e25c58948c161660b625cbf74cf7244b1061e8711c587a2e8d358585e1ad0977f8b1ce85212e2ab2093d38108c67ac09769390b1295fcaff17690b349c904e4fa721479041287be439f216f938c59562c3bce17170b7387d9c3dce540b05c4859644fa21ea12e455562e93161ea11644960843d4e1c672e455262ed8160c00b8c5c3004127a27273810823ec29f61cfb04aa82aac3d5615ab049d87cec2f76169b041d871ac5b127c2d188e85a042cc15c8b8593871349116285d04539922e394e14a70b3385a9c5d1a0aa6a445c300413624b0b0e4887a442a2e14650bca82f9489626b0b0a7d8b0f43d560b0327a15ac2eba164b60a585d0c2c671214651ae79342a8617545910c49742e16fa16bd20f15342e2f2a650b05f2912c2ca1724bd061e8c8ecb2172c3d05be5a42e18020c250b1287564b01647f319c4851946b9e27d123058598429025a0aa305c51acbfe60a6aad05c30041302174105a09082c946a0aa6a105ce7aca45a1f033ba15b02e38aa0a550bf288142a8171f670e268545a88170a870e268731ab0171cab04d582eac52220aab0ad585eac60c25bf2aff9c2aac3b5617bb05fd8ac82afe70adb100e8af428fe70adb100e8da22b7e773f30bab82134293d73f38e2685e343ead63f3acf4930e489b17df38bbc9c9b2bbe7244922685b7ce2e9a5774a6f9c5df467da0c34aaf9c96ec8b8965f39393823ec39f60aab0ad585eec1636378ea8f9c2c44131161f38a709111283e76ef320f45fbce15d260090e745bbced5e646f3049b82edc14ee4cf2a379c269c3ace1e6732d95abce28b21d590e338569c2e4e16670f53915e4114d6cf384d3933ce1802092332d987e241492164904a4878dc2a6e16b70f5b876dcd2e61475170d986cc28f215790b3c82de43ef20a9d041b830dc3bae1e7704748244c2a36171b0555876ac14b617fb0f5d82fecbf2679c52371876e2d2e708b72e3982f8c10260b45056285b14652248ed304a96ccc92f21e770515872dc106e0a9d0eeb8744c3a9a0af904a9882bcc3495c73abd982a749d6652b30eeb879dc3df208e904898546c2e360aab0ed585fec17f64fb30e5b94bb42e6d4fb38491875346b8157b3acd99e6cc3cee6bb31143902cad76714790abc859e416f2083714868775c3e0679c505ae82fec62a208e8b2d9c719c14ce66b2bcd9c7de462cd59b3966d8936c3e2a08930a728a6f2c3672e1b05628be84450e3bdb3e5953acec47245790b628ef6acd670801395987c94114a0acf0fd7963e2e5671d27215954ace102662b39ded9c71285671ea732595f2ce100208950f8a876942e020ae50f36592cede660be304899caf42cce22871ded85c9cf66640b391a3908f4ac715f3384289d38ade675d330b938599ca66620451ded9eccee38a0b66ad99c5f8c3fc608c50b6299d0aa667204505b387de42e4e3166ae99c7b0ce2c61da73c618248c395a1fa905ae87be42cce088729f18555410ce172731f1988f4158a15450ba2855e42cf22fa1055385a9cce266ed30a2287e14e7a667d30b549df4c174617fb0ffd82aac3d56151b0e5d827ec2cb608e90e749e7142c460c390b6487d342f721e312b9e5df4e3a06163d25e959f4e1246578538e982e8c3a064bd3bae98208ae7a709230fa195e14e3a60ba30e819974cbf2675d384fd9e74c2bf565d38e5d82aecf3a70aab0f55823ac3c0e5bc4b8e9c5fec3ff60aab0f55823ec3ef63f48b769c72b4e1a617fb0ffd8201c15561eab0ad58546c397609fb0b2d826ac10f6289122698230c3e861f4d047685c0c3c4544d3bce29014c2e0608e92469c5aa411d970d38600872b4f7260aab0a358546c1536085b0e5d827ecbf2679c50b1185c0c3e9a65530b54823a439d216c9202995cf43cb60b210ed5855ecf2c565538400830043d6208ed0fdd821ec28f625bb0f55856ac3b56165b0e6d822ec29361d3b0fda87e9c80a608e90e90822a43cc20c150af485604168249750b1c8529c3d7251130ec6830b4f1c60bad1143871c42f1617010e898f4ca80a70c3905b4876e2bf2709230e5682d0c11860ba30fa68740c3c457b938491872ac29b617bb04bd87e9c8326098305a18230c174614670bd1828b42eca0bad0f8a8ef6c2f161e6d0e89877b41456727ca0c9c26c4992608ed0b8187b24f38a15fb0efd82fec3d5615ab0ed585dac28b6175b0b8d82ce42e4a28910b789478a99270c010af685aa46c8e7f1305fd876ac14d6171b1448973142a4216c90f305fc4e18027be9041196764111a1ca1040a59c4e124615c50b8287414160a14a73a0982e8c16866d133d719444c3f4d6d138475853ac39d60aab0f55856ac2a3609fb0b2d821ecb7c6492ca889c2004172214b10bd685e2c3f16084b0e8985c4c1126151305f98782c3da616550578873842e020a210fe087c5462221ded1f405d04e2ff61ffb040382aac3d5615ab05b58546c10b609fb0b2d826ac10f6289128f196f8c11da17030f649e71448fa08e8adf1c57b42d522ecd0fec97312a7c77de331f1c219c2e4e2e1abef1c2b142f4e08670b9382694ed726b6126dc8be84a20559e38f5887d4c4702302cb8f1c2de4114d51e396cb83002c3c77bc506005078e124617bb043d82aac2b5608fb040388a042ef946e38e819bf02f5c71eb104d882c143ee20a090e3887d4c15a61d130b499538ad9c709230e719a4b2e9c7623d0b585538e2f16152b1d765138e81c66a20bc71c7d4c15a61d130b4985e2c2a56329105d65038e3d6209530aa98744c2e261f5305858522c38e217b53abc56d8e136216890a4487632e6c708510b588254c2aa61d130b8982c2c291617b505ba5558e3f1e1fd7170d8763af2c759d90ba19e712d2c7151b1bc882c6ae2c7147504439630cf1861fa90f7c8599c2e4e1da7381198e8c158a15790b3c82a9c2d4e1f032f1e82aa42d5208a93fd19e50c3f4e52ed0a3387534424e74cd1d949b36411da15fb061e825943d562c20bfd1c74142992))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfd0eee8f142e9f709b1207d8248ac9f709b104918973414b20a690e539bdec13f60aab207dc23ac2ff6090732e65bdee2fb225cd0efe871a43f8609830b5c5edee3df24d4d37745adee12463c211093825f456421e3d1433827eabaf71ef91b819f0f4495a592caabdd34ec3f52175d0ad385c9c3d4e497b8b338719ce57a15670a9387c1cf4f55e7b9d7687e2c2e261cf3040587e9411a9467b8e898a4faf4f7447b18448221c16ce17a70fd382ad4450e76b90bd6932f4c47a699aba3dc7ac42a5a092d1af0511ee61121eb105b385e9c54a676b9335e8e1ecc47a1fa70bd685e2c3f16084b0e8985c4c11261f530515852ac38a61ed30e798202c3d961d9330dd92cec38e2152d28dd8770c2b8617fd0f368228c3bda0b850a71546eefb8a6ebab0ddddaecec4a4ebb0fd19baeeeb620bc2a75ddeaec100176bb84008570c917a1fa33d5dd4ef43b021f810b6a52aee100217ad126d85e2c3f1608930e8985c4c3b260a53057985c2c3d1609cb05f987b4c10160bb5239d960c42b8648bd0fd1879b4a77a6a6d0ec087e04f749473ba59d960c4def15b3b8e259840cba754b3b84008764439623bfb05e085182fa7734470e58574ee16160bb51820534ee9f821ea70ad385c9c38ce1667045387c1c2a4e30892d1d8a94cb875413ba52d8712c2c96094b0e898224c2d260953351d518ee3c660bcb267e568ee54a6723ab51dc534c1526495ab91dcc22416ce1567221d9f0ee9e0a715aae1dc200413420ba10f838549c2ace56bca21dc549cb075783b8ea99256ab0771f0705b38559ce07722873b5c8e1ec2f5a4dfd11e287e2c109617130449830cc3aa616b112249696c3b854bdb852e8557411d953db8f2e829f4177a1fbd0a2e8cd1adbb736010bfd8201c155615ab0a8d821ece5b159db8fff82b5c3c9a1edeb8edc765c3c9a1766b0edc254c16a617530e898724c2d261c4b0e99830ace4d946db8b6195512f5b70c0105f285f9411da09810e4188462c5b714830ae687fd2f9b709230af185b8c2b194cdb8fd39d36e2d6a0ba6aa6dc23ac39d616eb0555856ac2f5608fb043d96d82a1b7080105a2823146522248d12e6828ac3c56092b0e898224c3926083304f98592cc48a6035311c875a42ad246450b568232412826a79058a5956e1002094131365e56e2df21c56acaddc61438e1695b8a269134292b7084d23b65c56e4892415aa8adc55a4a44a57f8a0adc87ec9e0a1dc305e185ff43cda161d0ac18b5ec11457a5b8f64827b2b4b71e6d0b0e8d7ea94b74dc53c185c96e3d6250390f168254c2aa61d130b8987d4c3da61c7105c8949b288b71cb53b5c9206ccd7a387b26fe9c06c174e1f270b938769cdf3717ad0bc587e2c1096144b0e8985c4c112616930fa9828ac3da60c330f6582cac3aa608f3204d9f7cc114e1d590bae9a66c164d599bbad88570ad33752bd180d85ac4c9fa0af9043382644294e1d050a649926c6e220ae90a8d8746c15561eab05cd85fecd136145b1b00858e4167208d90e4187e141152473cb24dc2eac554e17ab0e3d8ec72d1371cab0bdd8dc44e5b23b1d1c535026e16ce09130eae82c9ca57a301b0b5898c6c2df2086704c887564ccf2174d340d8229ac63752bd180d91db42d620ab10b7c8219c28ce09910a6885d3452221f031093948b4559209fb0afd877ec17f60aab0f55856ac3b560b9b0bfd8241c28b6175b0b8d91f64114e681b0e539e734c39a0a252105824e42a9208d90b348230c14525678b40dda294ec29481bb00d9c06e2c2a41f305935806ec1ca0ba6a00dc757416cd7feb84f9857ccdfd71d1304498212cf3d557ebbb5c968d2cfd7287b3e7051fae3b061dc3040087ac43ffe08a30ec185e742dca1ded0f86852d4c4421fc10b04876143c2145eb8f548ad82f3d716b5253c567ae3b0608a2b4f5c2ff4ca8949eb8f58856c4172244e30b58856b42aa61d5305968238c2e2608930a9187b2c3ee609c505028280ae5d714590a9287494178a16250eac879642ab22c8927e087c1c38ce15a70b9382d9c3a4e1ea705938599c2a4e156705338269c114e456b04098219cb6d623c5369256dae2a261f1305498744c1126169305e5878ac1296244905e18770c17fa69c4b2b5c2e44e609456b8a3a855342e4e15a724b5c2d9c1362092304099d2ac86521ea705938599c2a4e15670a53999e4114e6dab11e292894112614d30ed987dcc1716084b0f159632c2f4e42250a3289f4475da0adb0b6d82aac3d5608eb0f0d8296c2bb61f3b0bfd8241c1076095522e585f543cfa1dcd0ae6874f42b5a1f7105d1878d4d0623c810b535b6ae2a261f1305498744c112616930f1982dcc2f160bcb0a69878ac1296244905e1877f49956146513e882b6c2db61e6d055587aac2bda09290bdd85fec2cf608ed0f349172c2a9209eca655ca94ccd7974ab8f5087a9c18020b270b338549c2ace14a7333c8229c944a08930a69876cc3ee60b8b0425878acb19617a721128519475da44cb22e59d4ac6b9e5e2b1d08872ac13561d411e8f5d4ae18020adb0b6d82aac3d5615db0f35820ec12aa17d5041a877343a8217e0af15c3004124617951ae782f94130217410ea0900ac15561e1b0aed85eec2ef61da904aa823b4583a083b061d87aac2b5614fb0f3d879f413da1ebd0e418738c780e648aa015c26c43fb608fb160e858d43cfa09550ee6874f43bb617db0ad687aac3b560c2d0f1a855ac3bd60aeb1e4082c443ee216a70b18826228b971eb104d88248c3b7a163d05d18758c1146090504e285a142b0a16a70e3882b0c11e215ad061694d143bc61f71048382c1c2e0e16310555876ac2f560adb0eb582fac6b9e51f2a265caaf4187a3d3cac65cebb4156a4efd0e898544c38962449377e5fd2e1802098113669e3129e971ff10ffa5dd2e3ece1e4d05cb59d2e150e1e4d04935ed2e180209b1342587d8411c21e470f638771c144e0881054082a1c88160b89042685194c0960ac713e885e5417ca1ea139258261c16f27c4b17ee9992c127a16590ec35992e9ef2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77378e7c8588cabd21e22a39bd3f5cea4a60370b0a94cdc3f4d73378e2697d52a66f6e370ba69005439f25937055a85e9cea6f0c01146e851946b9e28f72425564defc6e228727aa929e43a2609532c7485a9afc6f7637342585e9adc6f4637271bd58dc10cd76378aaa9e75aac6f1c4d180d85eb28c6f2a53146e824f44e4e338904339c08411f614fb180d8255415561eab049d87cec2f76083b341b82d34e06d6837aa2c8c474e06f1467281bc28b42b596037bfeb87e9a806f16b537eb5ff5ee9b60ba737ebc593485654fd78e5a9116c171a164d0e2682e9c2b6a1fa728eb9806ae7af0a2b0f15854ac3a2608930b498254c3e264714baebc7934f87555d784918566c2ff65fccbcebd7d54171a1c4d0f268c224a3af6cd7226b97b5c3e4e7ad6af6bd99e4abca7f070e898712c145678212cd25eb5e174e5ffb0e938ce24110e1da737739e29a85af08c304ed8c5242c456cd78bd18581481ae55e5246b9e35a89af1d5d05d35e35e3e4e33893fab97fea91af1eb10ad898c5aa1af17fb04839601a81af0bdd24a35fd5e3d6209230e5682e9c3a4e08870ed387574f14e70570ee2873e42d4e706d255685a1438e21ca7047887644e9f66c57055582dac2c760b3b04dd829ec11f609fb041698bec174608070ad5821ece4ae08ed0ba182af43f86097d0efe8777438c572578b3282c0c147a3acd0ffa82f242ea16c578e9582cac2e561d130b898224c2a2615530499829cced5970578f588248cafe620111e108849c985a2b212bba8ab2413f615fb0efd82aac3d5615ab043587dac3c361f1b05cd8296c2ab61f3b0edd825ec2ef617fb04838286c28b6173b0add859ec16f61e070bad87d6417461d43378b94a5c28961693047982714150a5027318b871c2a52f0c010f58826c4395a1dad2c03830b42a5a1ca71e9c871c4152a08f10ac687dc4105a15210e44826043bc6306d12ad5bc5e3ea61d1305b985e2c138a1dad2c0382a14955a0c2d0b538c94490596317840087ac42a5a1dad0bc58212c28961d13044985a4c2a261d530479827143c1208b1108998c52822f0aa70f8185be4d7f657f310088f084424e4c2d2bba827ec2bf61dfb156482aac3d5615ab043587dac2bd61e1b0f8d82e6c14b6155b049d87cec3b76097b0bbd85fec120e176b050d8516c2e7615bb0b3d82dec3c0e175b0f1d9149ab7cf08010f58858ac3c56152b0b898224c2d2617d30f8982b4c38e20ad104588c7942f220c110b805a79e12466b7b05d1856f4bdcd61e784919079e11461d63317a57b9e60da1562b773c20043d6253a705539ad9c39f216a73073876b42f16084b0a258744c112616930a8987d4c14561d5304798228c130a09c505029a39e38e20ad11e9998c54116160e78a96824b4e8f6212d045187644140a0a2b0e898254c3c6614733b565ad9e424e4c2d15908ab2413f615fb055587aac17360a5b0bfd8781c3eb252670ed6824b4e8f608a30ec88281414561e2b0e898224c12a61e330a3982dcc3e2608b13b568271429a216a7054297bf2a4cf1eb104d88248c2f161f8b04258512c3a261713044985a4c3ea617b3051587b4c38e61d5304798228c3ac60ba30a81822143c7a64bd0fb88282438e21d9105028868cc3e60af0a9d3c248c3e0616f935fd8741440223c211093930b413f615fb0efd8ab2415561eab0ad5857ac3e360b9b052d824ec3e7617fb0483879ac2ed6145b0b9d856ec2cf61e070bad878ecb14e1dad0bc58744c145608a30eb182e8c3c7a64bd3d935e29ef78e14a6ac53c26c412460c2d04969d1ec114608f1051587dc43a267f070a5387414a64e14a33d93c78f4d6f626370ff085724dc59532786008248c395a0ba304168750c2c8a7ecd0ef18abb41301452786008248c395a17a305d18750cf18e0c010f58826c42f16084b0a2593d1c3a2608930b498529c3ea61533047987414ef9a50270e38828243ee220fb0ea8855242b921dc93d6d859a413022aed0476828a43939502784d8823c42a0a1f713a7d82714dc625f04bbe3d9af470f64dfd1ded9be6af78f0c010491872b4c48e17a305ee9251c154e1f030b7c9afecafe620111e108849c985a577504fd857ec3bf62ac9055587aac2b56086b0fb58786c3e360b9b052d8556c3e761dbb04bd85dec2ff60907050d8516c2e7615bb0b3d82dec3c0e175b05d18750c9e8e78c78ed69601cf68e0c2d0e538f4e411e20a950416856344ab627dca7a3c7e2c2e261ecb05958580c92497b47860087ac43b5a58070616854b4394e3d390e3882a543ea6158d0e89853442a42145304a982604e29208b0a4a3c7ac43a92764724108744c3ea61c4b0e389a91c67c976478f70876444102526d0b598724c2ba56a4784258224c2a6624070f365891efe0e1d130fa985ecc145608a30eb1824b43b5a1f8b04258512c2e2608930b4987b4c38e61d53047999e1c154e0c050ea48868cf40d67878f58826c412461f030b7c9afecafe620111e108849c985a577504fd857ec3bf62ac9055587aac2b56086b0fb58786c3e360b9b052d8556c3e761dbb04bd85dec2ff60907050d8516c2e7615bb0b3d82dec3c0e175b05d185c14920e0bcd0fb8828245dda50510e3882a14130a526d0b9285a9c1322088904619eb6c2b197f07840085b4c29e61ff30bc5876b4125a747b045187b84a4da162b0f15874c42b221713044987e94904209930f8999f4411aa17010a34874d4126a1e20a483c30042e0a15633f66856f4107a09813fba823b42fca1ca71e9c874846e817a078f588544c3ea616330e25828ac38e208a305c28f234491a59a52ed68f4cc480e1f28a203d88f4cd7a58e8ac03c248c2f460ba30ed68750c2d7a0a4506168778abff71f070b938519c109a2b470bd699af42f162c5d24ad5afee3e0616f90f115cfee3d6209230f36857b43b5a092d0a968228c38e217a30b02823c4c9f616850e539d3ec15560b6b056d82cec14f608fb04fd98bec174608070ad5821ec11da5afb8b3282c0c6f9214550e4687f0ac5f71d430b5e87f0c12fa) (ReplayFast.packedGroup 6 0x9c505f4826143d0a08a30e3887e8c29e217d90a39871cc3a2617130a898712c12666034bf4fc2c9c3ffe769f2b4f8213aed3f518f3d4755a7e823e0aa6b34fc299cd93d469fb94f9262c123e1def055a958dae53f0adb04ed82aac3b5617bb05fd948b2d93f1d273b279e9bc893e41e8b24fc5364f51d449fac4f8799cbc3d589f8600826c41246176d0fb685bf43dfa09fd0b1387b5c18460b792a3b87134109a411f04fd857ec39de099f042f8713c15561eab0eae872ac11d61f3b0b9d9447c16a21d5104c087dc42fca0a3104c65447e17ea1e653fb25047e29b2518f2c875787e8cde1f2716ad8826c174e0b270e26821343b4e580b043395fcc110e0c010a339dedcca1e17a704fd857ec15561eab047582e6c14b617bb0bfd8241c1436145b39f795dd451924a3505e283094154e1f033d97859942f2a17e515f39eb6ae7df1cb50fd3977bcf14e518f2af7577be178a0c250f2c85ef44c1155ef85a28231465220aad1246897341456162b0f15824ac2a561d130b898224c392616930b69852cc2fa6090b33e8822cc15a61c4d04268219c1002756f0ada8769c110e0aa70a3387e9c3e066bfb1cf5827ec2bf60aab0f5582e6c28b6173b0b3d82decc64248210af685fb43bda0b490476852d42e021665050895364394e1ee9333c877742b7a44f4bab7dab3cf69608870f5895dd4154e17a70a3382f14184a667935fd827ec2bf60aab0f558296c28b627710fd3519be3aba2f5abd37c2c9c16f254772b9782d14118a3291304a8986c91da248d12e6828ac2c561e2b0a958744c2e2608930b498254c2f165c4504b987ecc15a616b1055882a7416b209910a6890e3c3cce65af31d782e9c9b5e41e8b1d7c300414920949041b98694116d4dafa5579ab3cfd5e1466b2d7c248c2dfa1efd0afe91194299e0a230ae2827ec78ba0bb8bf57d763c178a0c25043385a9c154e420b046185524acf20a2936fe52abe396a15b52d4c85a9ce6921da70eb38519c3e066bfb04618e7ac13f615fb055587aac3e76167b2797823b42cca48212a6c8552475054f2f85f2888942b19572fbf3b8221c3cce4d2ebd97c26c411da61e32105883ec3c720b510fb88236474221631236d534be3ffe09670eb39116c174e1d5d2fa79ab3c3e4e0aa7043387c0c52226bfb2bf995dd413f615fb0612999e415561eab049d85eec1436145b0b9d98524f05e080d043a9d0bc54a65ffaba17c300428ca35cf12de82fd2f05f1eb10a339f73c3c6609330a99874cc3a26171304498724c14561ed30f6582cac3ee60b530b5882644ec2a0b393d6d853c47e6246cebee7d2b3c450e17ad0bc587e2c1096144b0e8985c4c11261693051587b4c18661ecb05958754c11e616b104c882ce4f5b6681b2367d878c2f2a1c650bd35ab3effca15aea567c2a9c10ce14671cf58a444d7f657f31228827ec2bf60aab0f558576c12761f3b041d8a94c12aa1465188e85e54187a2650afa7d5a84c89e1d5d05538769c3e4e56370a338e7ac6d12522d04fd857ec3bf60aab0f55856ac395615db049d87cec2ff6083b0e7d9453cffa266791b408729aa29f2a5324c582554623a0c3d0476857b4c641764f85c69193aac9f7b8f051f5993ee68a0ba2a327c2c9c16f2547705d382d34a89e261b3127d913c28cd424fafc785c02f89f080137c79678c2dc21dd10b805513e2e9a0866b227c7ffc8c72784fb21c9fe3c2f5a50390ea98224c3a16404fa81b826d2ff1f725b0ad657e3e1822758eb7c7c20043d622e0d0b088284463a21c70bdc7c27fc6a661d7eb5c7d69b438e14b8f847695e142f7629610f3e50e3e89d26320bec7c56d482715d8f8ff182d14118a63f2bac7c77441611558f84f287882cb1f17bb0bfd9efa2f31f4079104087ba416324dd52dc25463e65220a2b0e899e7a2fd1f09230e55826ac155615ab047d8201c66b9468f8a288efeaf51f15673aeb9643c83d14a8f851589644b7cd528f84d8873e411861f853d87827ec2bf61dfb055587aac2b5608eb05cd8296c2f7617fb1e0385cec2eb61f5925a2826a4177208ed0b1882c0c2cca4cccbd87d943c14464b45058187fec100e1eab0ad58596c2f36087b0fac823b413521db8b287cac84787a4fb2bc87cb9341245590fa73b87494178a16250f2c85564a41e1cb50b3e9d83c2c9a6af2bb07c2e9c2b6a09a73ebb8299cf3ee1e670bd39e75c3f4d520f8600905dc2c2a7d77200794fdc394a0aa504b78303c161e7ab7174682e34109a094f0bca90b5c3b5d400f8f5882a743aba148f0a879ff44ee5a0c050ea499f44491a08930ac28534cb2b553f784919e7dcd5ee1edd0e6f8583c2e1e2e8d3f3b82e34109a7064bcfbc248c2dfa1efd0afe82db42bbe090f04478208c5d1a7e7704fd8533c109a0aab042f8786c14b6482cb57bd4bdc61127e770a8754bde85ee7e772af250bde171a1c4d04268221c10ce1d270600826c412464a350bfc8743c101e0a2f17468793c1186162304fd82fec15561dab0e558786c14b617bb04ed920b43b72374905f287484ff9a1794bebbc30042c9209490f3b82f5c2fae1d5d17469f9dc186e0b8d04268a4343b723b5b0b11505debcee0ba6bf3bca01c80ed5e778b268d61cd5e54e7784d3931daecef0c0104b6830f4160645050bbe853ec39f643290f55856ac2cf61edb04f68d73ca0494c778f338759cc8ed54778b269e692c8ef0a67223bdb914f0ef4877200d941dc174d487785b387c9cdf6d50778b268d61c99e540778ea48901cc6421d68b7dbc221c3a4e67b6bbdbc56d4ff1557b7850282bc2cf6f0c01365b87294154a1ea50e4087a04bb6e1eaf271a93cdc135d5db7be5b856d4d56e0c0f3d5b82e34389a084d0bca856bc3b5e0adb0b6d87b6c15561eab0ad585dac2e761cfb1e5682df42a0640c2bd5bd3c14440e2446b55bc9c9c39f615ab0e3587b6c2cc26524be5bc5abc806e1fa6b65bd1cdc916e60370ada9e2dc171a7b4abc5bd3c14294e22070f36522defe6e16150bd38a94cec6e1fa6bf9bdd7543ade156f279bc2ad4ec6d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f4184458522c3a2617130fc5929e3ee83d14118c88749c110e08a70f7c975ec81be1cb558a0a6504164edd410ff18ca4414561d1319c482a9c3f4e159304a985b4c2f164b3b3a3d826b3ba8308013e2f8ce24154ee881311e85eb5260208510e5887e2c58a20bc10b8985c042916d94185d282dd33283c94105937a5074a02371136b6725069c6e7c5f19c48986b628339eb377f745076c8214590b12855643ab247f304bb85b9c11ee09876f00856d43d422d8918009262b6c83c641532085b9df4821616d320f69054481c64184c385d1df4831ef95d20c56d4fa71da418bd3856d4127a0b7d3e9c9037c12ee58212a2c97cfc3d426eded120c25f411f614fb0e7d82aac3d5615ab0e558576c12761f3b0bdd85fec10761edb0efd8b2843df208f704c3856d44992984184aa8c473d08315b50a32830f4b21588418b738585c3df215b5399c641065eb6e680f020c248c2e861d43191e60106747a0922ffc0e86058f0208ed055582af411f6097ce7c0c27b411d98f818b8091a3c38e1b781cc408515baf03178b0e898544c3ea6e380e3c0f660412458781840082cfc3e7e14bf0a9f85afc3c7e15bf0eef87efc14821c7f04bf820fbc70308010fc58212c2e2608930f698754d5b021d913f966b606100268e70f586360610020a2b0f1592a3c3a2608930ec88254c2da61f133f966e6062cb2e980ecc0c5feca1ae664ef4c0c3015be021d49165a85f64130a1ee9045187e8c80f1a181849187eec10f61eab0ad58541c100e580720f36ba062ff608070555856ac13f6087b1c089943bcd03bc8145408c6443ace1527754082dbdba02a300f540d336c9405aa81b35eaac0395031e2b207c62a06174e1eb1514085ec43f6235872a5e68a062ace1f071ac3af804164dbc818b3387a9c2e4e4cdb05d39b3e42b4e15670a9387c1dca0215130f898744c1126178b0f159bce481f198818b2c9517bd10315130f898744c1126178b0f159bce49c2990818b5a87f3bc1030bc10a5a87c34103a273aff80c7e9d7e0316b5315c77c0612f27c44cf80c5ad4123def018602855e410a273bd04e27dc064ba208010f5885264153208210b089ae3c2e01fb018a8d82c6c155615ab0bdd8f54356036243040072c063a26178b04d67cc0613e629ed17d074c063b821700c980c2c2cf57a170ad180c5b1c162e1e5f046b936f4d9e5dd018b5a8787b3a03151b058d85c6c155615ab0ed585eec39f60bfb2abc79406a24a0800d280c72ac54c2355d3f4782aac2a863de0cc80c20043d620a2d329f87ba5c2021ee10b709093c38e1e101922e8228c3cda0b3d04219c9f37c03164d20f9778062c2a6e7f0e5aa38043cce9600c700c7ffc6e1a0bf70bae87b7b2c031da70f938759df401c6018b64852a41301fa01853387ffdd4026e4504b37a80616ce09a76900a28063ffe08a70eac8259ba40341e90ada8749d04021ef9045360806114e08873e1ebe004168a08c505628ca444b9a0a2b0a958219c3a26169304a982b4c67127980fc00c7e9c2f4e33890bd69116cc47a66bd0bc587e2c2a8a174504338744c2e261f530f69947fc3d2a1d9505a69a3fc28ce0b273eb6994fc2af216a70e5382a9c11521f850e748546c3a360aab0f5587c6ce6c2167b04f4856f4157a55d704768740cf4b551ffa97f9a3fcddfe7eff8553855e4164d6effa37f91f642a36171b0555919fa8dff1cab04d582aac2b5609fb04039efa2a5ff37110593872ac13560bab0b3c82aac2b5617ab0b53827ec100e1c7b3b9b5a3fe2f761c7b055585eac2a360bab0574873a43f4e08010f588ce242f4e17ad222d99af42f161f8b0aa285d1410ce1d130b8987d4c3da6497f0e539be3c3dc216e10e3885c047a660b26a4bfc3004295208a904c085a9c2d921c7905535b9feacfe0b66a73fc5eb44f022e0cab3fcdc3488fe41e8a33fcc524cb1d7a7fabf989a42b4ff0c010a8d82b6c97d20ae90e748295438aa1c7b0f6082a846021747f8574873a43d9248d2a23fc300412460913225f829242c920949049b87adc176e0a770eb68775c3ab21ef904748546c3a360b1b0b8d82aac3d5615ab0ed58296c2ff6145b05bd873ec17f6177d05be91afc2c7a0ba30e718278c2c461db905c682d342e9a0c370e5b822dc3f2e167924769913a8d7f0923059b854f412c60a630f11878e4171a0b4d0ba6820dc396e08b70fcb855e491da50bea25fc769c3cce40beac5fc300438aa0a553b0c96b12a17f6439180d9fe3a817f1d673b9f82c9abe7f1ef9042b5bcfec8421f671b885dcfeddbe14790562855142e8a15790b3c8299c3a4e088718c8954fc171a1c4d2bba830bcf6be1cf6aa9fd14fc114d653fa0ef87ac28a7f693f3e1e998fc10cd693f8b478793cfc7e37110e5582aacb4e97e3fb9348a244163615ab0ff585d6c5621663fa06f82d34a47e7d8f1b88928fe154e55f30b53548fe124667df0e5585aac13560bab31b082aac3d5615ab0bd5823ec13f61f7b0403871ec16fa3681055385a9cd9c60ba30f5e8298c3e8679c4b3efcdc4428ce0aa70f5897f642efa0b7d0bd387e9c54a616a7051693364cd7a25bb3c7185e2c3f1628e10e8985c4c15561ed310be8729c83bf6f8f0f709f13c38e16edfa26f8271c3e2e16f70eac87be495be1c4d130d9cb7a95bf6df3054f5cb7eb242301b2e6f82d34eebe1d9eae6fd42646e22775f0ecf92d7c8d3e178ea26fc749cfcbe09a72baf8221c63226f5f04539037e3df25a19284c8dc42debf0b4d31279513aeebf1fff3c2755d7e171a1c4d04269097af6bf1ef92d0c9602c6e214b5f840087ac4180a08513fe2984b42d6209530aa98744c2e261f530f69873ccf08a1c7139b1927accad60a41055a85e92fcbf0b4504628ca444b9a0a2b0a958744c2d26095305699256ce8be0b8d0e268269c84bf08873e2fc519c114e08670eac975eae8bf31912ec75517e3f5209a72c2f9b91483d1585f85b399a7c28f216f90e7c9fa7c3d625477286d98914f2b60a570449830143a922e8d0a6987ccc15661f730f159e63c3dd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x545913936be46b4fe201d2c8c63e47bb821fa96348851642c4a15590f2c91fcdab221cb549c887a843d4e15270f8385c9c2b4e15670b338719d304193918e2a8295454a60be50e328b6242f761fbb055587aac13f61f7b0b118750c3d7a4b8eeac8c221c3a4e1ea70b938569c2ace1f070a938529c2cce1c67059399a7c478a15130f898744c1126178b0f158ebb4ef6e17a70b938569c2ace1ca70a538599c164e669f0f50970ec389a338910f287e9b8d2317270ad3a4c8428f21e250ee28209439f216f90a93a76843d4ee5110e33b4244396a1f070bd39a4e4fb1e7b4b0ab38221c2cce0b276d88a7a843a4e086705538986cf0ee5821049e89c9ce04208fb0a7d82aac3d56093b0f9d85eec10769840e848edc45be22081f05f78755c3dde098f0e2697ccbbe2315b53da58559c164e1667043397ccc154db711d18887c1c110e1667798885e9c2b6a7d8f3da5b6c46154e73d719489e1dc3a4e75372c107cc463ece1d575bc0856d4fb1e7536d188c289c132e081f0ada9a4e4fb1e14653b3b9d4dd9d4235cf125e8aaf450ba323b7420794462aaa156741308719d28c22a530f8382c9c154e166704438749c2d4e1fa72203ac185c0421d450fa2829642cb2582146c0b5e04394ea18171308bc043b5a0c2d0a96824b4114617a3286b82aac2cd60b6b054d82b6c2c760b3b053d827ed2822b4112d7da010411dae04105f287f0c28aa1cf50b46822ec29761eab0ad587fec3a0e32d0da08c2654152aafe0ca08c20043d621d910bc8874c438e21f5304698534c3a261713044982e4c29e61ff304c987c4c2c9609e10b80879b43f4a15290f72823543a6a1e20d7f0c26c539c287e10eeea9585ff027c2d0ff0857c416064f4ac3f0c30043d6209b104918d96c2c7eff813e16825f42ffe37c905818e8442d7a0bff1d66857043a4209210a9082e8c3bfe15490ffd8281c2bfe1eab0bd587bfc3bd61d9b0b7582bfc13121d990a7f87dc418321f7f04788777c38e21e3f0fa98234c3a26171304a9851cc3fe6085304588576439aa1e110f9c824d417be1fdf061f854fc16fe173f0abf852fc14fe16bf043f856fc177e1fbf0f5f871fc397e1e7f0f9f875fc2fbe177f0a7a823fc147e1cff04ff85bfb39c30c010f58826c4124614e152b08d96d82c2163f0a8c87465ff027c2d04be824d43a6a1d550bff87a64133215491be48e8442d7a0c3f05ef820fc17fe152105d1824fc3bfe1ffb0503874fc2bfe1eab0bd5822fc3dfe1deb0b7582afc15fe09890a7f87dc43efe08f105bf871c412fe1f530e3f8744c3f7e0b9304a9851cc3b7e09e10458857643d7e1f390e5f87f7c137e87810bdf85f7c28fe14f52b27859fb4ac308010f58877743f461d193e1685524742217d90ae0851cc14e61d1304498544c3ea609d347c07058610020c010f58826c41246365b0a8c9f0b412fa09991d0885af42a420ba30ffd8281c3d5617ab0ef585bac13121f710478871c43ea61d1305c987fcc13c20a410faa7898611f60aab217ab1e0304c314754a308235c171e3c9d042885ac43aa6089304259bce4156a1e1eca30fae85e0c208fd057e85c7c2dae144f0f4f82ad4389a08512faa82314e6f1f061c8308219b60c30b4546c08ca4320c3b7a1403082ad42a3ea7a0c030f1e843f5a14d70ba787134ad4208512faa85ac42d8a4c58dbd0de56c2b1e1c4d055a9558b4f432a5363d0fee84e66e0b26fdd0c2d14118a16c519c495963d74308010f58855842ec215c704138721c3f0e14470fa38531c156a1c4d042893d655b419da18f5087c1d6341ada18bd68ef6c2f161f8b0e8985c4c16160a2b0a558202c29162c510e6a85dd43f461e6d045182614167a0c4325de6c6878942eea14f50857bc3b9e9ea1040f82fbc3ddeeaa104c767a862b6a8ea0f750c5e9d5d4315b56750da4e44fa18ea184919a4e45b120a550bdd9078c38ca0aab0a518750c2df609fb0f4187f0bd5431eb10eab8553c174223c50e26821442a261f130e898224c172609530b69852cc28e60b730a6987ccc3c561cb11948ae60415a215e12bdb871c38943155515298719c3d4e16670ab382c9c478a1513058987c4c29260a93335e8744c2e2608930e4985a4c2e620b310a59851cc16e6178b0e95825cc29a61f330f15821cc129632915d90aac843f4dbb21855387524180ab98118fd6ac86110e0aa70e938ce242d4e73fb0a5364c87748208870a938559c38ce0b2705bc8749c3d4e16670bd387c1c54a6f9210f50970ecb4321c4d19c49602c861a1fa6fc90f648467122d1aec90c51d47842650f57409d0d45ff2797504fd857ec3bf62ac9261687e9c15561eab0ad5857ac3e36159b05cd8296c12761f3b0483879ac2ed6145b0b9d856ec2cf61e070bad878edff82e0210ff182d14118a329112e6828ac2c561e2b04958744c2e2608930e4987fcc119615b30b25822cd30421de90b74ba084154e706d0b5394a3c3cda1ca70b9e824a429319821aa2f8529bd0430801060087415fb8209810ae085c04cab64820f010ddf1cc93e78a7208b9bb9bff830c01049185b143a8a0a592c108729c8f9a17c50512b4f04154efdc10f8182605978214a315769d3ec12fa20cd050c883eb9783092334f382e8c675a7b26e9e0c5364a51e16a76bc0a3604b00e61e6fee0c2d442b92420aeee0c5c9d5b821d595ae06b70615ce1df70bbb82bdd3d81b5c18f7cb17042b4e15276f6069706c47a1cb0e2e0c23f439fa0afd05138265cbaf6b1410b6b87a7dd282144f0abc8713410a21e0f0bba8301439160bd90b49859cbbd831c67576067b063aee1ef747606bb062cce1ea74760f1b0428f2319104438229c3a4eb1413f7f71b063e0ef7416e60a0b0428b216250aac875642f7a47f3153085b9c11ee098704bb912fc3d42498ac160c229c3df2ba410bd3773066322b4c10e5a82ad4110e14f77a60c749c81bdb4c1844382004164e08a70f7c8749cf8be5d7b206fac504389a9941744082a9cc47add410428a4c0465221cb11628828ac17821d130b808222db281) (ReplayFast.packedGroup 6 0x17750f2082d542f4982098e258252c3a261693054988f14b889ac098b25b1fc3981308012ef985dd43aea0b810bd26502617faeff0f204c7ffda01214eee204cc3ed501184098f588f144fc89b809e404ac7c43ffea3f10be36a027e0120ba6e404c5a1c11ceb1f0f804c7c1c2a4eb1f0e804f27c415dd90099c3d9e0c3c01317ad0bc58212c3a2608930e2587f2c489267eaf7f8fefc41146cff18ec1858b42b5a178b04258744c11261c4b63f8c7f2c48921dc2fdf8c28ac3c561d13044982f2c2c9629bd12249cb13e7e315ad0bc58744c151676250f8668fc793e21e26e1f8c28b477b60bad12248212c11261fcb3c186b7c63d86a5f0e6f8c8f1492b58df18491873ec100e0b7d2ccc85df3cbe3e501315c697c63e4ec5f19644b27c30be309591b28873a373e31fff5f00853bb33e308510abc85ac353e3ab015f00727c612261da748f87c7c6134a0bb4d8f8d9af5ca025634c8f8c799d43e1e1f1df00823bb43e390410b0a8757414ce9ef0df78d49b438e1def1bcec872c33de31d674c288549c3e0e1c670f5385c9d83620b2711b9a91c428ea09a70ab38248d26e21cb5300d8221c3a4e14670b338569c3f4e2d1b2536923b4c47a76b9335e958dc145a3191045385e2c3f167d6d0a3c853142a8a17450abc9e38c3a2617130b5382a9c17a60b3304d9828ac3da61cb34c808529c2dd214c90e82bdc04394e1f850454823a42a361d1b058d85c6c15561eab0ad5876ac3b7617bb0bfd8241c2cf6175b05fd9bbfc2e4a1e951ce4b4dc417461e3d0e818c19d9f01d371b6719ee1326e3166704438749c2b4ee9710a3c85314158a15450ba282de42cf2157918c88229c2d4e0aa76cb8948fc294e75257d808dc445121d971a09c8dc451861e971980d8986c28ce6439281c85eb412a615530ea98744c2e2608930f4987e4c3ea61c4b051587b4c1866148b05958742d54e23191045387be4e64a17a7209c997cc6e2214a772589dcfb54e31fff2027820043d620ab53fc7aa6c4fe4a1e2d0b16871c4114615050401969b43cda1701046482744165209e53f108788414b20910d238c519c2ace16670e938269d3f621ef90eacbc1c4110e544f7a607c1c6396a08870433988f46e06174d3e1e9f5b4495a16a732589e43b3f6371e30453ae6c42b4e48ed6bd8872d4bff5d7b1f4d8828b43c5a08c7040087ac43ffe161f0ba6a86c439f216f90ea785744fada09530aa98754c568e1d130b898224c154e15130f4987e4c3ea61c4b0f698742c88ee1c7104da829648d1e09110b80879b42a52558edcd8c51642ab215a74c107a6c62b4ea9b1a476856b42f16084b0e898224c2a261f533c1d686c6aeea0866e0d8c7a8520621cb505938269c110e1d2763586bac63d621f530515871c465220b910ad68d7b43961a6b18fc082dd38d63dab12a278219db0a22a52ed58dcfcdb96214790f7c873e42df215a70a3382a9c10a25d290a898744c12a61cb10ae885a9bb96314670fd3828b5216214590b33b92c42b4e15674c188229bc963726915299a4e5786265f315b082ba4294e62d90e2c8729ce19a3f1b0bdd8a584d61590b195298599c2b4e15674c18830043d6231910453904e4cbe614a74618af0c456c20ae90aa4a38c5066215b10b68accc43a2609534e18872c42b82085104c085b24154db3318fa98c0b57ba21e850e53822a42d4d83318f58ba4c42b5a178b0fc58212c28961d130b898224c2d261f530bd9871cc3aa608f30e38bbc0417224a3f0ae8872c3d26308010f5882d14118a329112e6828ac2a561d130b498254c2da60ad30e3882e44cad61cb10ec082f042e018e31840087705e462b43105a282314652225cd0515854ac2e021d130b4987604170209530569ab343e4630801060085b442c229c310e538744c29521513370c6f0c62a36201d34b1670c61002159304a9a854428c18c318b3c855e4947db431a4a2856b42f161f8b0e8985c4c2a261f930f69b35443c21983191e28544c3e261d13044985e2c3c5632910ad6640c62b4e15676d6882c9d1da273f354e899af4c47a14670fd382004145a4cd94fa096db4f1c6178b0fc58744c2e260b330f0582a2c39961ed30e598202c2996c3d16ce885c043b8217c11b74b094387a3080166e8b35456ba1bdd18f58871c42b0a4544f6e8c20043b02c850e6e8c7ba589a2f8d10b806d74610021eb10e2c939fc3b021ee10b80871c42b0a39f2ece8c20043ffe1d8169286a746100214dd0e6e82b74173e151f0516933642f161f8b0e8985c4c2a261e0b0405822d439aa1dc17e2863b46134e166711b999af4478a31910e938221c10ce08a70ba69edebb5a3601b04d3bf945c5a231910a338599c2f1a66bd4968c8f14164de2d18b3382c9c389a66bd2e9487be4e4d208870e93a434359a31eb105628ca4439620a2b0b688744c38e216d332b57134610021dc161287e34610021eb10ec082e042f02656b0e3885b44396214c50ba282fa321a31667311e99af42f4e08010f58997cc294e1467059387e9c145a78e360a88936c175a08930bc587e2c3d161d130b8987e4c16660bf30f058732c3da61cb30b2ab7544298a1c5978a8b09442e021d8105c0995acfa75dd51d2a8b3544116a173d14de7354610021eb10ee0858442e021c710ec0995ab4aa308010f74b25443b82f1510b8085d143b02178105f4725462e6a16e514de7c54610021dc10f0885c042da2a15185c0872c382a332916580828abfca39e51472887be5f4a19e518b1285e9c10ce174d3d3f6394714a208670ba6b3a8413de0bef0eab82134cd7a23c4fd28c7ea43ab208670ba6a210578a208872aa66294639ee08f70ba6aba83a4a30b810fc085b5466c208f4e128c20042f82e080fe28c76042e01bc51e62882f9c16ee1ef90eaca114398a394510b1287be439eecea1047b65146b4321d590e7b9e9fc11ed845184a382f3c2b6a8850ec28d812c4fa19851840682d34134e8f90e428c7e0411a98851ce80942655f220ae90afd82fec495a1eab0ed58286c13b658bf0f7682953df23)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8690bd685e2c10961d13044982fcc145614ab0fe58595528d20aa765d4b582328d3c4690e53b0425aa11c469f864b80a308d3b82904007e1a610020b815358761a610021eb1043382ed46d2214650a338215449b68d4915a3828b416ca08933c7182eb43d16495b0bc587e2c2a1a1d0d05e08744c2e261d830a9885b4428c20a2b0f69871c43b0208a30a8282bc3575396a965d4f46a43cd98ba98ebc879e4154e4a3f0b53bf6a5b891a3a992ddb71248b8afda99ff68546b7b5316150ab38599d4b5208135ad4736a6450ea9f0c6d4f1aa42f4df5a98ab3ad6a6174e17271143aa7c4164da5a9c754b27c413bee4091c6d8275d55026ef2f4d4ddae4ffd69a28e4d4ddae5ec12a108f8d4c2f2ce1f21fcae8d4c77b417da17ed0ae182ff4534181a9859387de5a051bea997ce8817445fa71db0b2b85b5df0518ea98fff87e242f6ec9f10b3b65aa617861dc305fe967ab8d53b7294354e02a43f5290a9755487c1df051eaa99c3d8ef6d37928ca9335e988f42f5aca810bc58224c3a26170b0f4587d4dc3120bb57f1482d5c9576495ac654c20043d6215610eb085d842c02e8a90fa3828b4175a178b0e89828acbcf5e8a9fb9485eb42f161d130f05879b59e521f46c854c20043d621f110448b94a301531f0757948d3edb0920ae761f88785b5e5315277c1473ca63bda17ed0f9a7dca670f667eadb94c58543e0edd296594aaca42ef21ea76d948e1ec678ddb29d40482c5de4526f38d594f0ca56651cb298f1b85adc38eec808d994c7ffc15be0a9705978597d7011c329e214a10a593e21caf6204774a7305208010f5887b0d8a521f11044885ec43f621e977294c5d9c3ef2a5c0e294fe8a4101aa2295f14a18a42f9e0a2d0bb282eb42f16084b0e898224c16160a8b0e25857cce38aa248ff14da9b43cd9be29840087ac4159a6f39285e85e2c3f161d130b898787c2a26080b21a6bb745a6018629ec64ad523f45315670e3387a9df0519a29b8e2982e3d453752542f88546c7fdafb00f914c5e2c3a2615130e25b94047175a229847e853f439fa086d0fcfa90a43f1a171f051682eb42f16084b0e898224c15166b791aa8690a6156a171ee214f27c43abd8429e4f88277bf053081357e46e0a62f821dc10b9a660a63ffe88290fdbab7c43ced88298fff8259d8be20b66e814c7c9d8c1241e8f014ea3242a360b1b0555856ac395617fb0e7d9b76c6d01afc98f6188ce483d21f275be4c749db7921d59045385de459120b277164bd3243f4ddbc9f5e4a6f263ef20b26f5e4c2c9c1712d8c905338769d4792fac904d38799d7b91a3c98eb38269c3cce557b05d36f726114e0801776487e9c156a17ad311e8e1eccd7a178b0ed38759c174e1d130b2987d4c3c160a2b24bd8afaccfd6d6c90bf682fb43bda15c305fe8228ce4fa092d2bc882614296aaeb10ee0820c3dd93175d05d36bb2618021cab04bd826043d521c9ceb64c2ad4a57196c98bd4853a3cd930af93b0c69b2617463601155082df3f5935b6b5a6488f1457d658a104a98744c389624490ee182f0c17fa7624f164df0ec478a15130f8982a4c3a2608930b4982f2c3c56094b122498f13e9930ab5381d6d32629a60ad3044985a4d5812532514de854ac6775b8c98e3d8ac03b1931eb5618482e255501a8c98574873a43d922d5cf864c30042f761c7b055585eac2a360bab0e74b180415d1bf49840087ac58e125b6b4a04bbfc58112cff105e194c9563126c310be58224c3a26171304e98212c1596172b0aa5830cc291615ad4204924943c5a146305aa871c4b0621d750f36969b414a20c0d0b808232533118d498ac989e843b25b5498f5ab0c25bc92c549335ea15238a931cc57a246152649b617ad1deda11241126178b0fc5879e43ca6170b0f458744c2e260bb505f98202d78921e552c18b6923bc93080104d2bcc05749217ad1ded99af42f161f8b38e28744c2e26151505f98202d0491ba498e62b0a23b49308010f58b4924178217d104848543429ca1e6ce924c20042e1a17c17284689277892f1f10a8a609262eca17c14a846f126b0626b78ee24c300439d20ae93a3f82aa42d922800fa24cd6843ea614d30e898224c1796164b5c246112677b6387b5c24dc714f061d849840087ffdb31273257cc4aee2477b6387b126d85eb41126178b0fc582bcc2e161e8b0ba58744c2e260bb505f98202cb0621dc30ae185e74b6766a6d0fd1879545b222ea0ddc4c76246b421f5304698534c39a61d130b898224c392614f30ff98752c1796168b0b858592c2fe60bb52c18820043ffe1dc30ae185e742fda6a6d0a8687954ca8a1fa31edd7e627a61235a179847662654a6e188ccc4c7ffc48920b290f348247414b214bcd8c4c2f2daa11d189e984b02244891e1898fffa94251512c2891ded8e1ec49b617ad33f58224c2f161f8b0f4585d2c3a2617130fc987d4c17e61e0b0a65aaa24b0620bfd4644879b3551315c305c1a8a2315130a2b0a958744c2d26178b056988e83451352b96144c76246b421f530a698744c1126178b05e58592d71118c898451877b42fda162d1820a622438ea1fdd175091fac3ca9b889ea849a7ac3d5998898f58856b42a1a178b0fc5829d43a261713311087b4caf22bef0e044c7ac43896164b0e898224c2f160bcb0f15856b43c5a162d0e388228c2a0a0bfd6d048570b8e131eb14a04bbfc4a64a089304e98212c2e5615ad3d928ba03e6133bdb1224a4023a61314d304498592cb062ac08e184c7ad5ba1235a1315995fabba131f530a698744c112609f30f898592ce38a59b8ea84d666c178595098f2ab9427dba21700d284f98246b421f530a6982b4c3a2608930b4985e2ca64aac0914de854ac3d5a0bfd0bb18d843421371c533f57042617fa1e6d04519d8942e7a1d8525de7b82617fa178b0e899d8931c134bdb3f797d82617966feb0fe5758263ffa78a10bd679826289ae008d304c204d8c13c9f105b3618277e024604fd04d6dadca02ff00ed04c200429e6088b0bc5874ac2f5a15ad0e31828343aea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b0b03822ec2a0e08070e93830041246086758ec87a84172a16950593af165c59214670553977141746ca390a53824f43a0a25473e168aab42a423a10e51cc5964c3b68209392882ac43cda14d130708aab4f9b61d330e49820ace0619c39946ea30e558730ba7661cf49643f4d8c398b0a82c9d78b2e2c9044383004136208670a32a1f6439220a910f488745c13ce154d0bca82f953fb208ed0e4182fd41676173b055587aac2ff614fb297067f66124617bb0fdd821ec15561eab0ad582cec11f608bb040398b6d4d9187d98491ac76428ce0aa70f5085534497af2590bca8d73c89960c3d0b1e8529cb0420be51b0082e8c944a61db04769942dd0821d63044982ac43f761ca70f7187dcc3c5614d10f558228c1236165b045d8541c120a2cb50b53823e44c89b1d98a32bab643f52175d146ead9a410aa27d11b4882d942e9a0b6705938519c3f4e0a2d6d6cbeb642d4e1f83592ca9965cd920aa6fd6cc53e4d292e158ed6cc546c7fdabc30f56cc229d8c1292d9146e8da44164ebc590a3364b6618020923054e8ac043cba145d29ed85eec3f76087b0e3d82aac3d5615ab0bd582b6c16761607048d8596c11761507040382eac164ed45971648519c154e154d2ee287e54174617e50eb187e9c1302158105a8bdd6414b258210e53824f500822546fbace08253ab223c50a8982c4c45661d130b89879b42f160bcb0eb98770c178617830efe8218c2d4e0bf50ad68973411f2148d0546854b42f0a0b1913226756610021eb130ed85ac41562463b0a688744c2a261f530ab985c04d8da0c210e6885a9c38e208f90a2282b0c7a0e1fb90bc282c643b5191598f5aadca3c2b3ee5905558536c2ff60a151b008527578622b60f72cc546c39d2149d050a8736c3d561fbb0ffd8d80451c1a6598516be9638cb31fa70b5abdda3f4b315d10fc1ba9648cf60bcaf52cc570d6b3217fd0b72bcfc3e4b3093d26e06c967c4b21dc2e92cc5ad4450ee5f0f12cc2f2c3a260b0b054592ce3f8b30ab563546f167a612d45912248712c12961d130b498254c1526cdf0ea2cf9164478a413af22cc544c15261d130b4982f2c12967830ec2ce44652d319859adb5ad325fb3215ad582c87ad5d531b05985d3b0165a3120a2d5fa49849380b314676fccabe642aaaf828efccc78ac112692d125126be67573208e3045182ff5cf320bc3054e9cbabcf330bcb0be58744c2e260b0b0e25873cc29162c5166046ae663d62e3990451874b438e242510f02994e3c733090505fe994e4a38a0bc2feccc5e2c10961d1304498712c14561fcb14de891247775b5998fff879b468c6179cf2ccc7ac42a260b130f8982a4cb6d61d130b898224c2d260b730bc585b2c17961d8b0f158252c48920bc30ee1879b4b0627dc50ac1957e43c05ae9985338269d8c121ec30eb3b1a651b51969984438799d8d31a6998bbcbe8238d339a990bbc8749d1402a719045366a663a4eaa98f54cf94050c11aa99ee4c851642ab21e59450082c9c294e1ca711439dae4478a2449225e9ff43b9338f19538c82a74124608a70fd388a1de352e5f105e18770c174ecf1929ed8ac0410ce17bb043d82aac2b5608fb0b038201c164ee2c911e2912f4154e515b2ee282964b0420ba30e53824f42d7a1d7ce78cfb8242f598f198ed38221c3a4e09a7738c65c67fed20b76f38cc299d8e31a7198fd4a3da38e33b3190e338569de63217270a938229c174e228772809b3e3e6331fa9688c6cc662c2af1190ad38719c2a4e8d1905938219cc47a22870b938229cba52b4c915f563467923208a70b9382c9cc03617a7146e8da4428ce2b476540b4c2411261f132e949256b923315550b93b1aa3e2331fa90e33b44662a4edb68c88cc7a843ffe8e190fbe82c8c2e46082705138265c11be0adf0eacbfda31c331fff440c87da55032ba19052382cbc2eba09cf5f008595b74331fff0ad3bf0642dbe1fc70b4b85edc2cbe0b5f0bafb08646e22300125ed708663ffed6e90a777f0662ebaac190f4387b1c3b8edce8d60cc7c1d283214e70b8b8525c392ecce8ca0ce106428ee095f0fafb53a30833d819052fa8c0416ddd819ffb4823742b6ee0e8d40cc29343c9a3a5cc40cc7ffd43d289e97df4bffa43bce0b2f04578756557d1ffe9e7f48539c2fce17170a4bb7da42c2dcfe9e5f48569d140293e90faf8309c28ee095f060fb0c250d51fbe984fc858dc2d9e162f0a97afda357d393e965f4c79343f1a279d197e8535d7d5193e98f53820043d6215a776f48540428e215c7635482d1bdbd3d9e90b0aa97a5cbd208dd0adb8297d0d5217eef2f4c719dfed1a5e98fff85edc2cbe0b5f435487fbbb3d31fff3a5ea43a51ed2b9f1056b627a63d0e1e470aa387b1c3b8edf690ba3687a6134ef6e90f269676c3ab21ed73ba599d2c39ae0a677b348d59bedd31f074b74907a3add3e9a9058f65ba63ab2e4e90f538569d79d214cd0f6385c5c156e1c5f04af9bce5ecd2178b042582dbc3a2608930e25857cce38a60b90f0f6f3a6110eece8ee74c751dd35208c6f674c759c3a4eff68e674f53a5fed20c1774d48245ba9d31cef74d487c7bc9d308dd05e38725c2b6e092f04378297da1d21cab0555823ec437615b54074823bba1d337114874f87c439ade0e98bae823bc149a80e9f4d48747bfed309a747b46fda6179edf69919cb1aa33ed30be5047682554187a5c20c7b4c299db6d1f7698b0ab36a36ed30c01060d87f6c2faa1fd5049e830f429820c28ddb4caf6c1615db698ad3aada44672c608d5b4ef6a42acea609630487b0c2e4e166761b4855550d51c369f534b39a5acd21479057c853e56b5217a70ada8a374164e0aa70b53bc5a410ce36910a328519c10aa24db0fc18574416ca08930b8587a2cb249f169840088a1cc47a1ffd0428a67c439620bc10ae885c0526029f41162887e043ee9ce6985d385e9decd337115b34c8c6cfb1dd6698bd3ba9a554d21f790ebc879e474761557052b856d54751ea698baebd6a354d30ba705939806c51ba1fa749809dae4cd7a) (ReplayFast.packedGroup 6 0xa0c5efa2bdd156e8a1f6775228755bbe8b90814b8267d176d0a17477e2c8231b9e8b99450b0abad13ee8bc7454ca26dd17305208130aaabf16522b21d6ee3a2f1a143b4e161504338799c3a4ebc44f5a2c7ffd8d0a1da741a2857dc2dee098705bb827dd468b16e77e22873db068b98290409af16483d298290f618204c14ceb5450aaaadf236a8b0887300d8269d228a1e674c1487b0c1026a20564a276517228aea44cca2c2e9d30520813632c725178d0a1da70ab78585d048a1eeec8a2e60a428b21d591a7d8759c3ccec6854c1487b0c10261da70e93a2804164e30890433af165cb0a15557d22b7114174dfa45cc148204c149ad259429c7a91730521ec304098769c149aa2050e5aaada4114de2458ed387e5d388a1556c122c7a9df88b16675e22c719db88b15674e22c5c9c3e0e15274c14b661428b215250e9282f142c4a1d590aac8796469f62c890ad3830041246c6854c1487b0c102630892af2a2804164ebc5971648519c154e154d7cc2925ac153a1e5d0a2e8ac0410fa17bb0fdd821ec15561eab0ad5859ac15b61fdb059d8581c1236165b045d8541c17b6080772c285194bb8a0ba30eb1bd6143f2a1fa704aa85f946d7a08350ac082305eeb1f585cc148204c3d421695651c7961730521ec30409adf242f4df9858e5a856d50309d9858ad38719c2acea985ef42856d530521ec318448269d30521ec304098b22504098185cc148204d0152601aef42cb225ed0a9829040985e9df8b21fa6fb42c8ce53051b685e342a60a43d8608130adab4ce38d0b14754d4287ffc12ceadf11bc466a17950a08130f62b40a3950b1ea70e33b4a15650b1cc540d474a16591215270eb38559c2e4ed0290f618599db60ac4850e5a87c1c2b4efac904d387c9c83d21e674500b081454a5c4858ad387e9c77b61f07040087ac5923266bd5db4988f470f617ad4fa08b86c2f161d130fa982fcc3c160a2b0b2aaaea458a2b705423482f042a5adef0db82c2005f0d21700cb82c7ffc128e0be7049b87b3c3a5e97190b9776c163e0e15a720f4ac415920a1f2756828799d860a08f77ecc8a94c2f59c305f682856d53a0a14f7710287ddb3a0ba699300d7b416134e8204d682c7ea43cce09b10ed3a9415720a1771520285d1b4a0b1cb504d38221c3a4ea718dc82c749dfed21cb504d3a901454a5c9058aaaa4565b092f828d882c51643ab215590f2c87c9c3b4e0887570285e9df05208a74a0492c935c0b15550f33be81514025b6b754c82e9c2b6aae990a53a6164394dfa058f50ac814114efd9934ad82e9c153a15b559fcb4813640bfa090453748162aae72eb0fab788162d6ac9a8d102c5c9d840b15a74102c769d480a14790fbc85de4114e0a676c2c8221c99b690050bae9bcfc3ece8ba8d202f4ce428eac0050533b2015f4123587488cb26a429edc80585d3a4014110e1d271b88b5fe3200b0bab5b3485ead7191c005e7fcabfe4138e1f170bb7a0ce5f41216f6d7fcd336d2d31cff9fbfc85d75aff1f7f98443a4fe5aff308a72db5ad324164e23c52c508afac12a61d130e25828ac48923bbb059388f14ee41b3f98ad6828b43f4d93f98e93826c4124699f904e68a375b5b2b66946fc821ec2b560bdb04aa637e743f295f904928fbbdd0f195f98e7482ba412aa62d93810823b43daa149d042a667e753f20a675b346a7e61362092348bc85b3451badad943bcb07e543f30af923ec707e6180209230e56b33e4127aea2935629c084124a08252a6dba1e44e4eef910555853ec39f61f1b0bfd87aac2b56169b0add859ec2d7608cd6fbc871942baa0a650a4a823b42a321d1904c0857a4157a2a27576485f3456b9ccf9ec7c824946c021ce9057485fecc5b20aab04768306c293adbb9042a763e7d0f20aab0aed85fec7d2214fb0e7d951643d5615ab050d820ec2b76167b0b5db6ee5bef3085506008248c395a63c10466826053ed20be50b1e8598c11da09c904f661de6180209b10491872b42f76087b0555856ac3f561d5b0e5d826ec11f608071b009078cd61627270bbe82df4294626ad05ea8275413c61fcd042a8ceb417e20af90a7c98f04130209c10aa48529c2d4e1ca7055382c9c3ffa0851060285a146b199179d2dc87894124a1dc5041282be429f2a0b9723c85eec3f76087b055587aac2b560b6b0f758306c15b61cbb047d877ac12361ceb040389c9c2efa0b7d061e8299c180209b104919078cd6161cbd0f71ad1e414ca1dd504c0830a411a27f4b0a7483024c049b479dbb482154c78296c8f23cc299c51ba54db743c82aac2ff6d07919f68fa43d0f30c1b047d89c9c96c2dbb9459c912c3a0f31cad04358576c12761f3b0bfd87ed47d2214fb0e7d951643d5615ab050d856ec3df61e070b5d823356772dbb90bea821542c7a9f68eddcc300438ca0a6504768260418521ea90a746cee6180209b10491824f49be617d50e6082f8438ca149504c087dc411da1683051887aa42ac616a105d18530cb6c5a5b9f4dc997cd73720a6775146e6e610f615ab04038e19bd373af39665c85eec3f76087b0a3d82aac3d5615ab0ed5859ac1836151b056d872ec11f608bb0403874ec39d20ae9316c962fde6720c0104d882994292a09810614917ac2942b2b90bbe830d46c0209710bf06cae6136209237e5c87b34af0a6ddb0f7182df3f9731cad05339b76d1be21fb50ec6823339973b8b905558306c2a360adb0e7482ba51c1262d90614829956ed1b8b98600bc2e438ca0a65047682605417245eaf85cc5f543faa0c3d0476b02e541730a676d6c702e618021ce905748bd84293a089d0a60abb235e731fdb041d830ec15561eab0ad585eec3a3616db0a7d8586c39d20ae9470498b64185208ed0532a2ce726720854f99cc2154ec32b768e99cc299dfa7193398a4e82c7456c2092505be60ce73e02a718fe9ce54e4110ead3904539336db0b1ad398b0a8229c2eba08670e93bd9a563b195398fd4a70e4153a08877c9c614e7cb32ea98fc9ceb0e42c2a2b0129ed85eec3f76087b055587aac2b56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9a70533bf71439ce16b705db829ddd389fdc5cc14b47143c9a1d270f6ba17158d0a98290ed3b4714149a0a67052f8727d048a0b6ec2e2e60a5a38a1e4d05338735dd38bc6854c14b4714149a1e4d712285d5ba38b17270ad387a9d0389a1c58ed3a0914139d81c58b338559c38ceb28516448549c3e0e1d670f93907a412460a6743628768c178ef7450e6b61b1730520813696287ea59872088704d3b1a159e8a17570fb3b8913a58b09b14c148204c3b4eb8c5726287565d98a17714fa28751bd98bccc554c28573b998bc6850ed3bdd142eae1f675e228555bc98bc6850ed387ddc130e0b7751a26e3162c2ad0c578628261c16ee16e76ca2823dbe18b1d590443a8313a18b982904098555522b1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82eefe2d07a5af8acfc50513bcf139f8bb3c54c14b47143c9a16d6ebe2f1a1530521da768e28293414ce08dd0ee38525c3b6e152f0faf85a7d048a1f6ef9e2c221d678b) (ReplayFast.packedGroup 0 0xfffb1a153052d1c505268299dbf8a09f90f238779c3c6e092f0597822bd438a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b50 : f 50 = false) (b61 : f 61 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 99, 100, 123, 144, 152, 193, 206, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| pos 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 100 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h99, h100, h123, h144, h152, h193, h206, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b50 b61 b72 b76 b96 b103 b113


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
