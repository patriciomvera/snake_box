import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(48,true,true),(25,true,true),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(25,true,true),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  (∀ z ∈ ([(57,true,true),(48,true,true),(25,true,true),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(57,true,false),(48,true,true),(25,true,true),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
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

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 738238467))) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 78624276406403))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109330011298504530632850)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119309428007063) (leaf 101715094446217))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 88255274378863047984037892))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 30239992635415))) (.fork (leaf 65424633258007) (.fork (leaf 65425170161703) (leaf 65425170161687))))) (.fork (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977629) (leaf 68723839311925)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551661581))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 114912724033677) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135043605))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426780905495) (.fork (leaf 103367511405016791359471638) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025179297))) (.fork (leaf 141302345490641) (.fork (leaf 123709890961569) (leaf 141302345474257)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 128108608430249)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 136905775440087) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8523833451) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (leaf 16846315755))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019261) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 115457138711701987074490430) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4309257))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4342103) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047))) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))))) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (leaf 4456959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 16309125196))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))))) (.fork (.fork (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (leaf 15772418144))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 97) (leaf 469803011)))) (.fork (.fork (leaf 1275109379) (.fork (leaf 2348900355) (leaf 20341837570051))) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40134925950983) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 41233498071043) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 98416693764227))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 122109330011296305306026116)))))) (.fork (.fork (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 122713866609000723063652486) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 18143619751945) (.fork (leaf 123318403314792081432674440) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 51129505521691))) (.fork (leaf 51129237069845) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 52231030431771) (leaf 87046200935750735069642768))) (.fork (leaf 54428308889603) (.fork (leaf 54429248413699) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894275589) (.fork (leaf 125906229469349) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 106114751783085) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001260109979) (.fork (leaf 68723839311901) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 44535120453641) (leaf 44535120437257)) (.fork (leaf 51132727140421) (leaf 59929625468997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 101553310987325458780586000) (leaf 51132995624981))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 65426781003847) (leaf 47834326425623))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 138003407855771) (leaf 68725718556749))) (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374))) (.fork (leaf 141302345490653) (.fork (leaf 141302345441489) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 62129453998121) (.fork (leaf 110621361574202983892762670) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (leaf 62129856716849) (.fork (leaf 62129722499121) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955257345633878072) (leaf 8389615731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 141304358985951) (.fork (leaf 4243717) (leaf 4260105))))) (.fork (.fork (.fork (leaf 4260113) (.fork (leaf 4210967) (leaf 4243741))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4325685)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4227421) (.fork (leaf 4260191) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4309349) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4260223) (leaf 4407703))) (.fork (leaf 4424101) (.fork (leaf 4555177) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 4489709) (leaf 1204235))) (.fork (leaf 14362435670) (.fork (leaf 286739) (leaf 12215017526)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 15033720928) (leaf 11677884462))) (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 13691150412) (leaf 98))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x60e020e860741038003a1fed83fb05fb40fda1bec0bedc07d83bda0ded02f60cf6827b601ec1eed077681bb06bb782bb00bb439da0cec04ed0c76c11d801da1f6d07b603b6e1b6c0b6d01b6875b035b6056c196d04b6805b079b7c1cd80cda1a6d05360136871b60c6c046d0c36821b001b70fd607d681eb43758175a03ad876b036b40b5a19ac09ade01ac1ead075681ab06ab4155b01560e56832b40958315b822b002b43e5a0f2c072d86cb02cb4065a1d2c0d2df814b064b4125a012c1e2d0716c0c58345a0a2d01160e16e0c2c042d0c16820b000b43f9b07e60be681f343798179bc07983b9a0dcd02e60ce68273601cc1ecd076681b306b3705660166873341998099b0c660466803343e981e9be074c1b4d05a680d3075341a9b02a60ca68253402983c9b839301934349a0a4c024d871303134089a184c084de004c1f8d07c681e306e34171b01c60ec6836340b18331b8263006343d1a0e8c068d86a302a34051a1c8c0c8dfc0918311a088d00460f8683c36070c1b0d058680c30743706860286864341218021a1e0d838301834341a0a0c020de1c0c0c0d0206860302034001b0ffa07fa85fd40fe837eb82fd00fd43bea0df405f5867d027d403ea1ef40ef5f037a0d7a82bd405e839ea0cf5813d063d411ea00f41f75c1ee80eea1b7505ba01bac3ae81aea05750cba04baf00ba0f3a839d40ce834ea0a75809d071d418ea04741875c10e800ea1fb507da03dac3768176a03b50eda06dafc0b68336a09b500da0f5a83ad606b41ab5055a80ad072d7065a025a862d41168016a1f3583cd01cd4366a0b340335e1d340d35029a864d024d4026b0f1a071a818d43468146b808d070d4186a04341835820d000d43faa0fd417d5f03ea0dea82f5407a83baa0dd581750675413aa01d41ed5c1da80daa1ad5056a016ac39a819aa04d50c6a046af006a0faa83d540ea836aa0b5580d5075541aaa05541955c12a802aa1e55072a032ac34a814aa02550e2a062aff022a0c2a8215400a83f2a0f9581e506e54172a03941d95c1b280b2a199504ca00ca87a560e9406950d4a82a500a57872503254092a18940895004ac3e281e2a07150d8a058ae03141d15068a814506456091401150f0a838501857c3428142a02150e0a060a8105618140815000a87f903f970bf203f286f9417c807cb0ef206f28179433c813cbc03c83dca0ee503720d7282b9602e41ce506728139063970472007287d941ec80ecb0db205b280d943ac81acbf02b20cb28259402c83cca0e6581990699414ca02641c65c18c808ca18650432003287e960fa407a50dd282e900e978769036940b4a19a409a500d2c3d481d4a06a50d520552e02a41ca5065281290629608a400a50f9283c901c97c3648164a03250e9206928149619240925009287890389703120d12828940448384b06120212860941048004bc3f881f8a07c50de205e280f161dc40dc502e286710271700e20f6283b140d88358b05620162873141988098bf863102314018a1f440f4503a2c3688168a03450ea206a2e0544194504a28051079141c8b03220d22829140488388bc1888088a18450422002287e160f8407850dc282e100e170ec206c2816143308130b00c20f4283a140d08350be0a8402850e42832101214310b0442004287c141e080e0b86c102c14060a1d040d05814106414120a01041e05e0e0406050d02828100814380b06020202860141008000b87fe03fe42ff207f81bf982fe00fe43bf20df805f9f867e027e403f21ef80ef9037cc35f015f202f90e7c067ce04f818f9047c803e07de41ef303bc0dbc82de406f03af3c1af00af2197904bc00bc879e60e7806790d3c829e009e70e3c063c811e430f010f3003c0fdc83ee40f703773e0bb803b90edc836e016e4337304dc00dc87ae41d700d7386ae02ae405721cb80cb9812e062e4117200b81f39e0f3807390d9c82ce00ce43a73069c029c864e412700273878e038e40c721a380a39808e070e4187204381839ff041c001c87f641fb02fb207d986f602f6407b21dd80dd9c0bb033b209d900ec0f6c83b6606d81ad9056c80b60736783360136431b208d800d90facc1eb00eb21b5905ac01ace1d580d5902ac86560256601581e59072c819606967c14b004b21c59062c022c86166085800590fcc83e601e670dcc05cc80e643b301b3302cc0ccc8266403303d33c1d300d321a99054c014c872660c9804990c4c8226002670f8c078c81c6436301633018c0e8c834640a303233f048c008c878641c300c321a1982860086438320c180419c3030103200190ff407f485fa607e81be905f480fa077a7837a017a433d209e801e90f74c1dd00dd21ae905740174e1ce80ce90274863a023a600e81f6907b481da06da7c16d006d21d6906b402b4865a6096801690f34839a019a70d340534809a438d018d302340c34821a400d03f53c1f500f521ba905d401d4876a60da805a90cd4826a006a70f54075481aa43550155301540e54832a409503153f822a002a43e520f2807290d94c165006521d2906940294e192809290094878a038a40c530d140514808a438501853c08503052082900140fe483f2617c807c90de482f200f270ee406e4817243390139300e40f6483b240d903593e0ac802c90e6483320132431930464006487d241e900e9386d202d2406921d480d49815206524129201481e49e0e4806490d24829200924389306240224861241090009387e203e240f121b880b8980e2076241b1205881989f8262006243d120e8806890d44c151005121c8906440244e18880889004487c203c240e130d84058480c243a101a13c0a103212090900840f048382606081a0905048082070270604020486024101000130ff807f885fc40fe037e3e0bf003f10ef8837c017c433e304f800f887bc41de00de386bc02bc405e21cf00cf1813c063c411e200f01f71e0f7007710db882dc00dc43ae306b802b8865c412e002e3879c039c40ce21a700a71809c071c418e204701871fe087000710fd883ec01ec4376305d801d8876c41b600b63866c026c403621eb00eb10358c3560156202b10e580658f02580c58822c401603e620f3181cc06cc4166203301d31c1a600a62193104980098c3c601c6206310d180518f808c070c41862043018310418c00603fa20fd10be803e8e1bd00bd101e887740374605d019d104e8807407b4783b401b4435a20ad002d10e68c19a009a218d104680068e1f500f5103a886d402d4603501d5106a8815406547e095001510f2883940194434a3052801288714418a008a386140214400a21f900f9103c8c3720172203910ec806c8f02c80cc88264403203d220e9181a406a44152202901c91c19200922189104480048c3e201e2207110d880588f80c4074441a22051019110488c02203c220e1103080d08e0a1002110e0883040104618100811000887f803f8785f801f8437c20be003e10ef0c1bc00bc219e104f000f0e1ee00ee1037086b802b8602e01ce10670813806387f0470007087d841ec00ec21b6182d800d843ac20d600561c32c012c201610f300730819861a600a61013087180318781180618410c200601fa107d0c0f4037420ba101d00ed0e0da005a10cd08268006861ea00ea1035086a802a87c054039420ca102500c508228600a01f21079081c806c8705900190874841a400a430c900490804843c401c43c0c4034420a2101100e1083086042018210410800807f0707e003e086f04178007830ee006e08170433801383f00e00f6083b040d8035820ac180b007304198204c018c1c118001821f4107a003a086d060b4003410ea083500150786500250402821e400e410320c3480148202410e200620e044018410420801007e060f8007810dc082e000e07c3b001b0205810cc004c0806061e800e81034086a002a0701400e4083204090031030440004087c041e000e03c3600160203010e8006808140619000901008087800380703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc710fa4482a62fc60a330699858cc16660c2b0b95826ac3e863d2984f18354c2c2535298bf18d0a42c6609730b558dfc42c261e890539879cc166608b30b1582aac3e860d5304f14d0a62fc60873061585cac3d121f4304f18dfc41aa617731de4c584c11661daa99e4c29242cba09cb0ee585f2c2c660b330459821cc1516098b0fc5875cc3e6637f1163887a2413123e090fa485aa4511124c990448c82470e23b489864c76942c862b489fa4c23445d412f49930087e8c2b31274991d885f8a7693156711244ad261572080b0605858cc12660c2b0ae58e5263e86294985ee8597262931f910af582ac27c9317910ee44b9263b4a16430fa182ae4185616330405489262c6e080105248dfc458e21e8904c48d2242c661d8b04e585aac2cba25890455832ac166617330b458292c5a112589840085f8c13c60bdd0fee8208c2c2616430bd187d0c2c560b330625832d416420c349a44c2a2c59e215a51444c57e42fc930898f558584a411317e304b9875cc2ee616330599822cc18561dcb0ed58cec25a133af10fa4877c413e216810660830d419693e098400831c42ce2168106aa82c841969320997788290c781317e30439829cc3ce616330599822cc2d56162b05558a7c26fe30a490ab4879a43e912bf18bf1825cc2ee616330459830ac2e561dab14f8c7d0c63e309e305d18fbc62b2616129778c21cc59a20bdd1ad84ebc6149217e3041485f943b4a2ab09678c200410e60a8b04c587e2c2e5609e311b882ccc2f161dcb0b2e87f7471620cb491b8c2004149217e30eb9826ac3e92156904c4820a418e216710bf285a043b4a0b210b09832d410460d549638c20043f421e610b404e1c62fc60a33069987ccc2c660b330459830ac135617cb19d8c597447630bdd13584f6c63e8616430b094d6c62fc608730539858cc166609cb0b55858ac2cba26b18fa18590c556308230b094cac616661dca9158c2a544c6228310f0c82864194938b1859087934186930b1864e834f44a613f3184008768410c216809398c2da4101a09610f4485ad47a6316730b998292a6a6316230b2e494c62e7a1e529c98c7d643b720bd90aec484c616320d1906524b8c63b060d190f1c498c6193a1ed90b3e87d626463080d04b08c3446ea216b49a18c59e412f20b169c18c203443a128318ff1855b414a61df49fe8c272c2cb92fd1864e8d7442bba1f990fac85b641432087d0aec82ee26ba30c9d0f6a824643dea0c3d0f6c48746584225211b908db463b661fb30b19822cc139616ab04958ce8259a3165d1a68c58cc139524d18fa18ce44115528d184318597261a30b6904b08203414612f5193a8829ca6ea30c4b13a8c2ccc17653b5184068265a56a316330b954cd462fd6371104b5855b46aa30c87044e495462cd60c9b0ee44a5462cd60d1a98a8c327418fa087d0b694b9463fc61f1b0b4d87eac3ad608bb0b8382f1c152a089d0f8e855b458212851855a8c1462c560b3306254fe462c660b3304e5858ac7723165d054185b0a67230b330b1548e4654821dc89ec8c567c3f2216ce9ac8c7f8c19360abb04438571c57c21dc90f8e831a42bda0a950b2987a4a65230c2f0fc885cfa79230b910bc88273a692329110558857ac2fd61fab04b587c6c190e27e09b88c7f8c2bd617eb0fd5825ac3e361ec70643877243d2615ed0f8e4a4461802172115b0484462cd60bea9f08c59943d252e118600832743b2a17950acf875b4113a25610b7a4b04615a61e929a08c7f8c2bda0c690f4982a543d8e3fe18fd5822ea5fc3166b04434df862bda1e9293f0c772410d21f1c95f0c221c2b8e23e19600822727bc30c9d04c38331c2bba15e3063e82f8a63c3160d051f4878618020c9d0ef48329c16ae090f0bc7831dc3ef217e119c087d642cd60d5a9c70c2004149216810fa48248412d20a309bb0c5a94128a16849db0c5d8456c31ee10b204cd8618aa1d7491b0c2004149216110f08820c24ac336a10ebd4e5863b9629618599826aa62c31fe30f8d8766c3d8e23a09b30c7eac2e0d2661860085c1c76821fab04708578475412c618bf1828cc40c225209c30c5f8c12e62c211030c58cc2c061e0314404de86193a0c3d049e82f8a57431da5045c4ce86618232a091d0c77243d262da18b048d6863cca0a6892d0c200468020a4894d0c2ccc1a6531a1840085e844c813ea1863582b6a5d4309d9055c4da8618d61f069350c7eac754317ab0b204aa8615da1da89950c5f8c49421e031f908e3042c2524a18bf18230c158616031050c574c2c253f218bf18780c7b813721840082924544216810ba885e84146225c10eb487d224a4317e30519834cc3e6616330599822cc185609ab0be589f0254430a4905308a7044b821f489610c5f8c12e61d730bb9858cc166608b306158772c3b5627c198608584c2ba638c105618f7061486165c96e0c7da419d21dc892e0c25a43ea20a3094e0c75a41122163090e0c786c1a361fab0b3587b1c110e2ac1960087c7265830c9d0ffe877f42bb92cc1852485f8c169216129c60c574c190616c29860c274c2c860ac29fa0c21241892090913a0c23c42c813b41864e85c1c110e1fab0b3585eac2d0e0d1b06ad8577418921dfd1e2085b625c830a6104aa85ad24c830a610b404e90613b208b89520c7eac3e3532418b1985cac13c53c4186008327414b2167d0b20827043db130418541825d240830bfd0b6c4fe063f56166b0bd58346c2c82090904244ce062b8e2c0113404f60618020d1b06ad8c604189209c10fac4c60618020a6b068d859043c1208489340c2fac193608871940c2ac419623c818f8e8227410d217290ee44e2063f5617aa9440c30ac118530818fa2827f41ab13f018f12879142fc937018600829ac1a3608490624878247a031f710b204b4063cb60b5b0fd5825ac3e360b1b0ee48282410912e018b3c87ce26c031da51300c590c2d713a018ee4833442c8132018b528759411f20bf89600c90043fc53401940085a02480317d3041987a4a50030d330599875cc3e91) (ReplayFast.packedGroup 6 0x1d6b0ac34a4d6180217ab0f8d8f8d62c8209910ee44d8d61802086b041d859042d820ac104024f0d6152a0c650f494d0d616da1e92921ac34941529383584d685ab413bd30358ffa8265a406b0a490eb4825a43e9137d584f785b7c3d2e080d1b904cf563d8a21e091eac786c3f560c3a96eac8704109135d5840088de4157139d58bf18580c3c061f4290eac3564166615f2976ac98c42bb936d5840087a24131228f917aa4cb56155608b30f394f35612da1dc8966ac261c2bb934d5942885b0a49ab087304c44e3563db22631186ac200c2bb920d584b58321a7eab1d6d19a84bd563ce216809baac30043d8e15c70fd5859ac2bd60a6b05588d5563b22164092aacd25416d217650f348aa542ace3654972ac2ff42bb936559bf8825cc2ae61d7305b985dcc2c660933059985ccc11660c2b0b95856cc18161dcb0ff9876ac13c623950b4e89d22472b08010bf18da542c0615930b0982e8c2c86165d0b808fd225d2b09ed0ee44da563e861d9f1f904ea563f561ec6954ac200413d215e90f9382c046371349584008fc542c020b0104ce85e7477893f158bf18b794602a261518f28780c1206169d0ace87d0c4cca0c2b0b15858cc16660a730f448262418e224a4930ac200414921e11048887b9c140209010f118ef14148624d1159c4c05610020a490bf18580c63ca1e1104888280412021e23139c8ef125bcb08010f0085c043d3a0b9d15624c796100232090f448262441ca0c710f118999414862f590b40834842c4231450b198202c60f20cb89072cf59456ca27651e528c1e24ecb2c791b3c8276256cb15f918e28a1e442c93d659432857e4638a21650b198929419063a6490b2c5f8c151634390bf24d9962c4216809332cdc944e893a65852485f8c12e616ab125287d242c260a9d05548c32250cb080105248da945f721f4904f882aa42be21df117248a6942c660a33125285a04153a344494d2c5f8c2e563b6904f182e4c750936a58bf18c7147af21613041189294794b163305458eda4590924a58524825cc101609cb0fa48fc842b4a22a89b92c20042fc60b010b808e8942c061e03060987d0c1856162b0b1982ccc1a560a73045587a2451f209e29d12c20042cba320904e58572c3d1216330499834842fe20bf10b1085cac18160b2b1b008c3e2778b0a8f15624af163fb6083b0fd5831ac3e361ec7065d8b704737129c58f2987a4a638b0a490b55876ac2c6608b3054585dcc72892ac58400829242fc6374504408784412221ee70b2e8c3243b963f458599826ac40f137458ecf89d16100217e30b40828cc70e216330b018780c18561f429ca2c7d242b4a17e498a2c21cc14e209889f22c200458c216809b22c31ac16d526458bd5829ac3f56166b0b838571c55812c459f348584a688b0a4905ee8208c107a2ef11a9489214131209e306388dc142b4a0aa90af8877c4750a16430fa1830ac2c561633059985bcc101615f306ac8bd22750b17e30b098598c3d56093305954b2162fca15a51b82492162e5608ab0b1982ccc2d56162b13a44bc163ffe16be9b82c292441121f489d82c5ad460a216c29982c5f8c2c863f211682ce5842c25350584058272c7e420ab89482c58cc185531058b9582aac2c6608b304b9879cc64093a0595f88f024640b37f104c44881610020cc10460826245ea216309c02c2004149232310b5a8784410960c4b0525824cc166617330f5982ecc2ce6163104c487f243e821e9098fcc300457c2166b0535859043b220ab10af585fac3f56096b0f638321c47c124f98b35827ea71f30a6b0b204a3e617e220f8987cc598c13c520f98bf88598a7ef30801041a82c842cba1e8915bcc272c66f31633043948de63c4208b89ebcc76942c861f430615878ac2c66173304b987a2c6fe217e49b3cc5f8c17e61ff30b1985ccc185615ab1ed84b1e6172617e29a3cc7724152a3fe10f8d4a1e62c66307985f98276240f30a230b094fee614ea0af497dcc5f8c12e617730b19822cc18561dab0fa18590c1726161292dcc59ac14d539b9960082a5253730a8f1a5c4c6e62eca1e691bf8855cc126615b30605823445c0132b98524832e4117209a904684d2e610020a491a34890e43c2209110f5382f9c4992273985218f8e4567317e304f182ef417460cb904058302c2c6609331db487aac7de13e398bf185cac1156163305998202c2d56162b055c87d0c68731da51f78490e610020a491aac87e8474323ca917ac8b1c43d6209b10f248235c64120a43054485d945db2172b0b19826cc17e6080b1fa44bb6613c60bbd05d18f3642c6609b304058fd6279b317e31db48564c2c261eab0499856cc18163f59846885ae25eb317e30519834cc2c660b330b958eda4135631f096acc58cc146535598bf18be6462b209c31e544c56610020a490ece8a9643d6208d7190485a2254b330590f5e8278c2e560aab0b19822cc12e61e731fcc4c16657e23c091fcccdfc43d112f9984008292413623a191e548a864153a22990b19821cc13161f8b0b958278c3d7a1dbd15f8832d46fe20989066082a341aa922998bf1828cc12e616ab05d58dfc47dd23c0904c48c7c4149217e30f95822ac19560933059985ccc2b16168b05258f8243e9216a90f5485f942f2636198b0982e8c2ea53a1984e185f8a54330a490bf18f2a4153a3d691db4858cc146609731bf88fba43e863c090515858ac3c560989049982ccc2e66158b062587a2c7c121f4905c985aa42fc93ee9840082924137a1ebd04f187cac19560aab049985ccc1166158b0525879cc196a098906608f8246ed3168104f887d2276d30c2b0b9587d0c46d31ebd04f14f5a62fc62e690fa187af4188609e30b0985cac7cd316330b554b9a62fc60c2b0b15858cc166616ab04558584c174609e29a34c29242fc616030f018240c3dce16b70b4e856bc3e860c2b0515858ac2c6609330599828cc12e6080b0ac5829cc18962c711bf887a2413123e090fa485aa445530aa9055c4f2a649921ea7046b892a63c4633c89c54c5a043be2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x987046d8776456fa0c9c9f41c32c415620ad11aaa49a0e2d563a83948282b0a55071e3d1941c31f42bb92283864e87f8c124a0c191f01829942cca1fa50ee487c6c1936169b0fd5859ac3ad61e5b0fed85f6c130e0bc7131882be43d2615dd0551830127c070c9d054a8af1411760abb0fd5859ac17b6168706ad87d644c621ed905cc8577415f20a3d06024bff61492172b1882858cc14e22d4c99fec5f8c2c2616ab0f55858cc12660a8b064585e942fc921fd864e87c6c11360c9b0fd5831ac2cd61e5b0aed828ec2fb609870fac833e42c320bd90fc2857743cfa0bb89bbec32741ab609871c6a4adf61832381c99bec30041962356d16bec2b442c81357d853285b44152a201d06584c5f62da61e9290bec7f8c3c360d1b0fd5859ac3b361ec7055d829a4152a15ed1a3ec7c943d25247d86158564c2d85287d86008578411c216409fdec30ac2d852fbd8ae38def6686a2be093dec28642c813bbd8bd5829ac3f56166b045d8af846b7b1f29054a496f62d8609e306a98fbc2637b099b0454486f62fc60b0b0b5582a144d7b1fa30b094eaf63fc61f2904528f2d416393cbd860087f8c115a206d0b20875c41892256d0f0d8870416da1fab0f768f1d2567b0a190fac4ccf617d60c9b14da4f4f618020aa10f90821e24a7b0b330bc985a2c2fc9313d8600832c415620ad10b688f8d24c7b0c01065882ac43e420ac10b204f0f62c26164315d04d0f63f220ab0921ec5fac41aa089c941ec300410920c4906048f4025fbb1fe30bd48799410921e1b068d87eac2cd61ec70443897763d2639dd8f3682c7253bb1e1b0f2d822ec2f121f590bfc82a524dbb17e3050987b9c2d6e39d5043f858ac76ba0b3305308795461bb0c4b0b5a483762c56215d059985e8c5a69275d8f5e8597276bb08010615858ac125616330599822cc14660973062587ecc7939215d8bf1830ac2c6616ab132ec308c2c253a5d8be08590254bb08ef1ed685cba44bb0c9d0ff182d0c16061f0304ae87d7416de0b9905dc8276c3f5621b493cec30243da20a6895cec248c13bd339d84918565a473b0c9d0504821142f0a0b7d05b14e6762e5608ab0655858cc1666173305198272c2d56162b05258c6845d193c9d8b408c684406a0ab50490828c2513b09230b3f4c2761a8a0a6304f14fc76185e356d0ac8877ac7d420938958ec3004196215eb0fd585eac3b3616410604829a2523b0a7504fa4c4762b463de0908ec5a5c105a1d96970ec58b45be9361d9ac8859ac1a3608490fd485ea43e3a0a951a0ec2a1c3ad61eba9c0ec98c43db223ed0b1c480762d76096b0bf54bfb62f520a949bf6c7dd4178127ed85318253277db0c9d043a8f7b447db0c3d0aee4f7b6193a1db5053e821d24bdb2a6d06004e7b613be17cd0aef4c7b6149217e30b95822ac2c660b3304b982fcc101616ab0b45880d43e9209d91f8087d442c261643055c4fdb62f560a6b0fd5859ac3c361707064d831246a9a089c96b6c2cf42f05356d8ac882ac24adb0c4914a88af8252db0c0104d68312410921f1d0ae085c24119a1db49536c2b0413820a389136c5eac14d61fab0b35857ac19360ab105c88772240db1fe30535899142cd61eed064d8571c57c234350ee44f6b63dfa21d096d6c29242fc60bc51cd6c774c2fc929ad8ff88298c3d1232d504f14bab610020ba1063085a02755b1e1b068d85c6c3f56166b0eb585a1c3d8e08870b638b132615b3df50b40482b610f60a7b0b3d87eac2cd6096b0b4387b1c110e0ac716264b4b62be21ea50642494b6101a169e9c96c2004149229c10fe485a0417e208889b16c26ac7f69262d8f2d8356c16b61fab0b35825ac3d8e088715f082b1c4a99282d8b5e82662605b1db30bd9858cc2e6616ab0f458fed42fc92bcd840085a0413321e3316e6c24cc3de535cd84008b3342c620c910b408873614660d330f99858cc166608b30615826ac2f963fb51dc84b3363b6629f50b1982a0c7fa128cd864e855ac729a1d6b0bfe857f42b0e15dc9da6c20042d02156111a6c28cc2c660cb296a6c25cc3e91354d8694877224a9b2cb50f8e4e5362f560a6b132287eac2cd608c70ae38b2d457c13a4d85bc8345a549b09cb13c6858cc2ce224d49626c32743d5a089d0f8e8b2d4609b15fd0bfe857727f1b1e8904c4877c47b69278d85248272c3b9616330599821cc3ae6308c9ac6c22cc2f96165c9cc6c5f8c2c061e0306614863612e21e5519da4ba3667ea3fb50b5a82ad42d8617dd15fa48a36152a08bb0b5d87eac12d629350bf582ac2611b1f491bf8877c43d112f0d85bc85fda6e1b15790f9749c3616f21ece9d86c29241466097304e585aac3e923fb51e0682ecc3f6629f50599822cc5c1b0c4b0495898362d6a0ab505618c8362fba09bd0b2e4f03610020a491868858c416a20aa90b40823043e8216b51e98832224feb21d11dfacf3d467e92bf58bea8597267eb16fd067e859727beb0b510fa44b7d6126e0b670557887442b2d29f58ed987ecc2c6608b30b55824ac64e926f5853a857d275eb0c01064e877a417d21f589e7ac272c3b9617cb0b1982ccc11661db30eb987ccc6e412f758f498ddd616da237493baca68413553b759482825ca56eb08a904c88d9d246eb0bed058e4f5d63fc617ab053587eac2cd617c70ae38a71242eb096d0ff68b9d63e1a0acc9b3ac2d0c11520c5106864a9d6606a0a3e993acfed42d8522758b358571a78eb1ec70f494b1d63fc61dc90434857b42e621e930ab6825427f6b17e304e9882826f6b163305d549ed63f561e5a9ddac27c42d012bb58b3882622676b16b51e98826227b6b17f104b8896826b6b0b990edc496d612860bb89cdac334c17d929b58ee485b44196121b58f2d82e1c5d6b0c030b6c4dad641aa17ea935ac2fb42e393ab58bc885bd2556b33810eda88ad62cd60a7a9e5ac7bb43d252cb58ff182f8c3bc61f930fa987a4a616b16290fa4482d63fc60cb1053485fac2bda096b0f4985aec164a0a949e9ac2ccc5a6b08ab04f14d4d61892253594a88ce02726b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17529b6dc5f8c3f4608850b0985aac2c660873054589b2a69b717e304cc8d12c3de609e3049987e8c61112f5b8bf1859e43cf209991a2587bcc13c609330fd187aac40f1255b8400829243d6209b105444856e10020a491d658afac4b361eb104d8856c42d6e305a9e2dc21cc3ce6163304598c86c155634c2982dc5f8c1446280b05fc83394151208730f39858cc116609cb0b5582aac5f65259b84008f86c6d3639d5160d858ac184221d49b4dc200414461e2316798c204184216611c4d8bd642ace16809c4dc2004149217e30b2e8572c3b9617cb049982ccc11661ef304d587ccc3b3216130b408cc143b4a1e1104888ad227c370899160d8248c14461e231405892aa643717e304e585aac7e252c1b840087b9c73aa0c2b0b15858cc16660a330af985a042cc230809df5c7e8c59252beb8400829242fc6092305118788c7f96280b12558c1ac64d615bd05de8b9a457e23d691e0482b0c13c6172b0f95822ac19563f0b0b19824cc16661733064c85aac1756082b0b4582acc2c261da50bf285d4c2c4a15f90f418262415121ff50bfa826c43d521561050087d2264d708010b2e8572c12661ef30f4c85664184237249835c20042eca0ce516558faac2c66172b04f182ef42cba15cb0ee5824cc16661ef30eb985664120237f09f55c2004149209730b798dfc43c22091104808d4142d312cab84008c8ac149124ab8400829242fc62c730b09826943f4609e30b95822ac2c660b33058582d2c3e961ecb04e582eac2d16165d0ade85ef42ea6382b0bf2879a47856322b8f58856c417f13c2b8fff82c342dda1ff104a64e0ae3ffe1ef90b42857c470153fcb8f7385adc73aa0cc50615858ac3c561d6f0b1982ccc2e6609730539822ac3d1637f104f185c14110a26cb9f2185f9275970801052485f8c3ffe16790f3c8579416ca08e515f98de2c2c061e030f738293c16be159d0609833143ade344b04f18c274110a157f10a9829c43ce22bcd0610878843d1208730b19825cc11e61ecb155087d22689708010b9582aac2c6608b30b79879cc7a1609989bc5c288c2fc6280b1b458584c69161fa304f182aac11661e731f458341413f20a889f45c2fe43ce22c8a9b45c7aac58e609331f8587bcc13c60bbd0f4c4b22e6a16348b9f858278c69460bbd0ae58b7343d313f0b840085cac15561633045985bcc3ce616991e85c30841a421e889a85c200414921fff0fd18278c2e5626630b19856f415320a33058587b2c175616810b4285d4c1292380b8ff885bb2501717e304858342c2c66093304e585aac3e562fb295f9c200414921eb104d8856c415120c7304998342c17f131f38400829245ee60c810ad885adc14460cc5056b8a28c58e62cc09679c5f8c13e61df30b1985ccc139616ab06558beca5ee7080105248c6cc11021ee704a48fecc58e60a230bf18584c3f4609a504f185cac2c660b0b0f658272c175609850ff887ffc3c4623d29639c5aac13561633059985cac3b9629c304f14fece198a15a697d9cd28c2c2537b39b3087c6a4f67315304f14eece6526080095d9c278c6b6616131ed9c354c174639489ad9c5f8c2b26082313ae87d0a6367095906628c64c3d7e37531bf887be410020a491b698d74c3f4628d304d28278c2c6608ab065582c2c3d9609cb05d582ccc2e6609850b4582acc149615f105f887fc42fca1f4917fe859e412f20bc90ad08248c3c4633d30b4a87a54132a0b0f0f0085e7c10be0c97059782b3c2ac20b2d045a82fd46b263d9299e9c7ffc47a7165d06218b74e2dda17529ae9c7ebc11f20a0b0f05858cc2e66172b05e58d28a6da717e31969823e47e8a160a9969c5f8c724628d29e69c2cb43e5a09de9a69c7f8c3d8e0c2718be4a34e10e6172b04f1827e4160a0a889ba9c5f8c12e61d730bb9858cc166608b30b958582c3b5609e3047c8c54e144626bc90a9c2a2414e60b330b45858ac2fca17430491859e412f20bf5043f856bc105e1f9705968ce4c4e86337d0bf58d64c12d6096d1aa84ce4e40da09ed13224f64e4d0225b919be4d64e2fd6371104b5879b46aa131939751859e412f215e505b2823943d7e22e317894ca4e18e2162904a082622592717e30eb985dcc166608b30ee5876ac7e272ab10b2e4bc4e10020a490bf18288c124616130b5587aac13561dab0b19824cc166608b304398242c2e560cf30b85834cc3b96177305fc8278c3c460a710f388970c3e920ca91696821bc3f5e1e2f0fa785c5c3cde165d0b408218c13e2096f0f4482cb42b422c710fe0831bc3b521e0d0676881b43e3a36b519be48b8e10020a490bf18204c51461faf113182d4c174626631a518272c2b961dcb0be5858cc12660b330459821cc12160cf30eb987ccc17f20a710f388ca8c3e9126638b95858cc139632638f118597244c7080105248278c2e561f2b0555858cc126608b30519825cc13961fcb0685879cc17f21e230538879c42cba1f490b408310c13e21fbd051087a225d4717e31f918d48c102628a30b374ca8e2d0209f10f4487f043b5134a384f18788c1746165c9451c26943f46324110de4fc8e73aa1d6f0615828ac2c66093312618342c2c4a0a7105fc4d48e2fc631231c91c58cc2d5620789891c21cc12160a8b0b958278c14460a490bf18584c3d5609ab0ed5824cc166608b30b858582c2ee637f11e6187d247b8622c30b12829c4640217e49ee1cd70c7a8617e49ae1c5a94438525c385878303c53871e2306318597243870a491e6187d2445863d430bf287c1414e20a889161c589467f93cc39696859ba59870b6d0f294d30e3f4609e29261c292412e60b0b169687d2241870a951f01822ec710227439db08300276871fe3055d8571c68fa0a949ea1c29242aca162510de87d242c6615f104398f90e2bf20a889721c2fe46c870a710fa44990e3d261e65054a4a90e472208ba9921c5f8c12e617730b19822cc1856172b0ed58f4a415852043923e85f8a7f071fb90edc855f4128527839f418300277071f1b064d82a6c3f56166b04b58796c19b6) (ReplayFast.packedGroup 6 0xc211ca78310c4cb9394f8fde82e8c4b8d314f8400829242fc61fff0f9a828842d02094106a08588c2cba09bd0bea876f418ea170d04f1875d42d1a0c230eb2829b42c26164916e94ce3e14660d330b1982ccc18563e8e92c7cc68414c20d331dae82ccc7d1f362d0b614ba3e14663d0f069949a3e3ba616c31a6a8ec141856162b0b1982ccc139608ab104787f742cb9208f8ede8ceea7e1f0bdd1787c597413961633061582b0c4086230f8ba28881a7a1f16330599830ac1356360e9c87c7e2c18961633059985aac2c56360f9fda82b0a4c1f174515074e83e128216809507c20042fc61dd3123b82a745eb2347704098b1e44086163305f98202c1116164b157b826f43d7a09e30f95822ac19560933059985ccc2b16162b052585b0c116a16830ba08355255ef08010bf182b0c1456162b0f15824cc166617330f598562c1a960c4b045587a2c13c61dbd05de8318c2b261d93045a85d041aaa16810fe08a9dc149209d9065c85e942c9229ba953bc5f9478ee0c7505ba4f1de149217c90b484d1de5cd235c6923bc5f8c656e36b7040989edc7f6f165d11038ea0c139527b78fee82f74100216c30615858ac2c660b330ec58312c115608b504f1828842f460c349b5bc5f8c2c2620430b198c86a656f16ab04d5858cc16660c2b0ee58a5242d8528b793408a544109120b784d58fbc27e6f16ad047b4bcde3b521f489b9bc3004193a0c490f0d8246c1a361fab0635859ac2f56168705b5824ec157616410aee82a5442620bc09d1bc5ad4641a0ab4991bc5974188616129e1bcd45c14c230370b19825cc406a37d6981bc7e2c1856204317208d71a6faf17e304e58fb5c2d6a0c4b052582ccc2e66162b065582b0c13c60d530f5e8c86a7daf08010fee823042cba163105d987ecc166608b30625824ac156a09bd05614a35e10020a490bf182da412c237171dae85b0c15863857174b858cc1466088b04e585aac761a16810b248b15c2fba3f790b2e82ad418860c4b0b0985e944a792c5784008c8c42c4227309c2bcce5c2d6a0ab50bee826f47ef224971ae6858cc13160d5499cbc7e2c18960a4b0b1982ccc2e660a331d8682ecc2ce6392d0b184ba5e149216b30ed9821cc3f16163104c485ad43f921e750f484925e10020a3304e585a042cba0bf10bee89cc26e2f22050b5a87e2c1896163305998ec34176629c09a8bc5f8c76ba16c305618564c17ba22069f0bc23141a8a1e769b0bc32743fc60b030f8185ee2642f099904c24885e2d5609ab0b1982ccc18561dcb1dc84a05e18020c9d0ff182d0c2c823d3d055087c8416061db90aec87c943d260cd318f34979e168631e69cf3c2d0c43ce31e7967382c7243cf0c9d05a1857b410d23b430aec8fe0a55cf399d184e4cb9e18d22fdd0532876ba59cf166d06864d39e3f720bb904508274251cf0c9d1873c57742e3226309fb3c3004193a084d0fc685cf45ace08a90f6085dd42ba92d678ff18214c1a4a1ea29cb3c597418860ac298b3c30043efa1ed90b6c82864154216409d33c242417d92a678600829ac1a3608490624830244e81246793938584a70cf32c10f6c4a19e18020ac10b78859b42ca12fa7866d82b6c3f560c6b0f8d8246c19761dc917f6821226b4f1e290b9483124113a2fe1068d4869e3fc61e1305b689ad26d4f263d042449a9e17521dc89d53c78a44f752aa78ff18ce1c7c2229c69e53c7f8c2bd617eb0fd5825ac3e361ec70b5d8990c3b912f278fd5857ac4c7927278b4185b0a764f35350424824a44c7a3d278ff185fac6e22096b0b298d542524f17ab0f8d8e802424f0c01064e857ac17d61fab0b3585eac2d0e0d5b0b6c87b642c320a190aee829642c81302785358356c2db22fc78f6c85e644f7927c78496820b415ed2bc78f4a82654116923c78bf18e48c18552dc78bfa828fa6b8f220705614971e3ba6215d0b614a71e6afa0a95114685aec15a2096b1bdd49b1e2bb209db05238fe0a658f17071c4088c1a798f090712638d31e18d6086a9263c781c120e1fab0635857ac1136313c97a3c3004193a0b43050a85f4c580209c719c3831ac17d217e9056e8576c2c8e25b490a3c568c2bc53e47859a82ed25c8f166b06ad8ebd24c8f17770656833da548f1ff104c24c91e2f3e0cad0b4f4f11e5f0e09e30f118a342488f3b870aef4e11e3f4615f10544827e42d093f879a518be1e15fa08fd0b2e49e1e4ab616569dc3cf34c195a0bbe99c3c7b1c2b8e0bc70fd5859ac3ad615eb053585a6c62792187852485f8c2fca0a230b0982694174a08f9172148a1e3cb63af49e43c3004193a1d9505ca87a7c3f3e0cad155a4821e3f22179106524bc1e100231050f448bff43ce23bb49983c31ac3f8d23078b838321c3f56096b0f8d85fac6279290785aa859b415e921078b83822727c0f31490ba74b81e2f461fa304b74981e114a2cc29d03c2fac667a179105584881e2fc62ffb0b0985aac13561633059985cac3b96275d04f14bfee2fc60c4306a985974477609e299fdc58642bb923fb8f118cc1442f609e3040085f8c4aaa20fb0b0987aac135615ab049982ccc2e6615b306058772c3fe6165d04ec82ef456721fc1195c483ee3b4a34a305d187e8c2b961dcb1044824cc166637f1060585fcc64d63a409cbdc5f8c139616ab17d9485ee149217e30b95858cc13660bf304058272c2d560bab0b2e8584c3b4a0ba30ba9827646a0a35d50ad4823426f7717eb065849eee1a52243d05584aeee1246179e99ddc5d1413c523bb95a88272a7b771e731e04822cc3d7a0aab04f14a6ee18ea169105ba486ee2fc608730539879cc2c660b3304598272c2c560aab1ed98278a697708010bf18c7cc42b61fa70aeb8557c2e020b9d151d85d942bca0b690f348dfc412e615730bb9858cc126608b30b9587bcc3b5609e318a98d9543b312a3b911d833143f5d223b97ad8256440752c3b93c1877ac66a20c6b0eb685e446379203b8bf18288c69b616a51b6d8278c2e5608ab0b1982ccc16161ecb0b5582eac2d1616130bf28590c7056)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f2186639d082de43084912cf8238aee430c01046385b1c3f561d6b0bd585d1c2e3616410424824243c1208e2be90c32743fc61e93349087b1c2b8e1e5d0fd5859ac128e311cb490c30043fc61e930f638271c2b8e1fab0635859ac3c361f4705358c6046f5e08491b378238ad4430c492510c786c1636171b0fd5825ac3ad6168705ad85b1ce8430c9d19608bcbc3bc616d905be85772d043608106248786c12360d1b058d87eac18d6166b04b585d6c2d0e1ec704cd82b6c108e1fc7055d82d6c152a1745054787ffcf38216beb6e0c32743fc60b43049c828e418a62d6cbce0cd1fc17ea64c10b3c825e4c6821675336087f8c16da1e930b3287764f182174eb360c3274168608a9192f87f0c3ca64cc10ba78345c3f062935059e85e643eb14cc1864e820e42b062ed4b260c767cc18144c1930685b0af1830c9d05a182db42e5240c116b6828e2c1833a192ba0503063fc60b6d0b9487a4c127216650eec55d063d7e4740b3a0c3034147d47418ef79e502f68317e304e585aac175636190b2e54d0612460aaeb1a0d350411523c910f4b829441a2d4d418ff182db43ada1e930b32822baf2830a230f118a9fad28309e30f118e77ae283172b0455858cc166609730b45880d42fc94e418fff859e412f209af189e85e5af4831fcf0fff909041a7e1ff50bcb82e4415614241852885db411515c418b3591602d8830923043f531062c6e352f0f6f5510612f20996b220c248c2fdd44418aef820343b2d5841860082924193a0beb04439160416620b1d0b0c8354415a20ced0b2085eac2ad61fab0eb58786c2b0e08490aee87bc4157a165d0ae58772c12660b330679875cc5e6d458185f585b6c15760b31051c826e41529518185618b77c588a0c2abf40c30043fc60c490f0d8246c1a361fab0635859ac2f561f6b0bad8781c3d8e099b055d8221c3bb20a950b32826e43d721e9305b68cd7c115208510b20858d4121209a0b040c5dc481030923045f5fc065abe16f0af80d180418021edf0606828fc4cfe71012280859ac14d60d1b0624821243ae217710b20822fc12121745065f8a9fc41ba2726a280c7f8c157615c70f498254ca20171018b928573aa203325f054a825b418ca08bf0b378351454fe168312e35980610062e54a300d20043b92169b0eb582f1c3dbe0c0d051f899fc2fc61fe30f498254c6776172b0455858cc166616ab0b158919a90030ca9060087b7c3c1a0c0d04cb828fc6cfe1fe5133f887fc2cd60a6b060d8346c54ce2d7f06248a0f43d0216f090ffc29242fc61fe30ae38589c62fe1e93043687fb412a616d3042182b0c18560a2b0b19824cc12e6164b0b558352c3e920c750b0982a442d060b7496bfc300414d60d1b0b208f97c1891317f8ff18221c2b8e37e1058e4d9fe5e7e267f84c985d1454ff347717374c9fe18021e09055085ee412c9347f8ff18786c1a3621c10fd5859ac15a61ec71bde4defe12521f2912b64eefe7d7e166b192f834a412da0c49048d85c6c18d61d6b06a385b1c428d3ebf868d82d1c198e0c49196f8578a557f28bf0b358346c109217a90fd482a54683a0b1c945fc2aec110e0a95063482c725e7f34111f1f859ac1a362a67042485ea4152a0cbb0f5d831ac3ad608070543823b416393e3f8ff182aec2b8e2642931fcdebc4f3e166b0624834a464bd3c3f84638331c2d8e1fab0b35875ac2f561f1b0f038221c2e360c490424834a467bf259f11ba48f7e18020aa10b844b77e158617531bda830aa73bf3a1f1baf4a77e10921e1b0fd587c6c11f615fb0ee487c3413da1ecc996fc5dc42b4522df86248937c10912cdf941e82dc43b9124df9acf8c60271bf1e930f6387eac450d20df842488f5418892f5f86a18d34a6ebf355f178749d7e2cd60abb0ae38f0d266bf1fe30f098ddd27abf09190b204b57e52be0c009aafc5f8c174620789cafc590452bf09c10eb8895446ef93e5f84e08ddf25cbf1eed0b1a857324cbf166b0535898f254bf32c10b6c4c97e3fc60abb04438571c152a2c11058e4e17e2bd621270fd585a1c65813f9f86248be7e4b3e08489bcfc78a41661279f864e8786c2e361fab0eb585a1c2d8e2bae9acfc282443dd259f86008242453dd299f860087f8c483e0c0d1f8f85904181209090ee4834a412520b1d054a8d27e15a60bec924fc5c6c4a3e1d6b0afe85b1c3bc53f1f8ff183124109208f10eb8877242f521fa9054a82c746a3f165304764947e193a1e1b0b8d87eac3ad616870b63857742ffa1de29d0fc5aac135616330599830ac3b96275d05614907e755a266e9c0fc78346701281f85068d0f2603f0cc71bd7857f43bc52fef860087b1c2b8e0bc70fd5859ac3ad61e1b053585a6c1892084914f7c59042c1221ef8eb8877227ddf0c01046382b1c2d8e1fab04b5875ac2f56168705ad85c6c2c82386704e08312261df1f1b174a8c5827edf08f1066a8286418920bc11b228246a66df17ab053587eac2cd61e1b064d8e5be189208490bb8858243b913e6f8648855d25cdf3d2f0bf14d9be121216409337c312457c20d291ac84c9be3fc60c9b0bcd82aec110e15c70f49859943dda2da1054a8eaf43b9137af864e8261c198e2baf8aee8778c147a15e29ed7c7eac2d0d2daf8b3682d54113a17070f8387eac18d61e7b0ebd8fee26d5f15850eb287a12755f1fab0f0d4aabe3f4a0b991ec0859ac3eb61ddb055d876e4152a15d90b928b40472612f2f864e8e19c65821f3d05f14acbe5fc20b1c9997c75942eca27869e97ce8bc10263fb69a97c559c645d252f8f99822cc2f9629489897c5f8c1a662e8f05998310c416d262f8b418584a745f32b71b5b4a8be135616129917c7afc485d222f8400880d476ba08c10b18490be3ba635cf1f8782a742e8a0a231a3b4bf3e2fc637cf86218fbc24f9f16ab04d5858cc16661f8b06158772c4c1935cf99c785b0c18560a2b0b15858cc12660b330b2582d2c3d9609cb0fe585aac17560d4b0ba585b2c189608ab13478963c4c1e08010bf18c53c116a1e550b2a85a042cba) (ReplayFast.packedGroup 6 0x78498ff182d0c10921e1b048d8346c16361fab0635859ac12d617ab0fb585bac2eb609db05ed85cec3cf608fb0afd85d1c133615bb0ebd87bec1a8e1fc7055d85dec110e0b5b0b3d82a54154a2f051a3f82fd4b6127a890f4999dc416da1d710454831441322628906865ea263fc61e1305698c97c3d9a096d0f8658a2618020c9d0ff187a4ccee20b6d0f40875c413a208a90f60821442d8215d93d848273485a217b50f8685774149a167d043e85a8c2f720cf920505ec263d6a1ed8ad84c3004193a1fe305a18768c11a61e9304c982db4163a0ced05a687d3482121d7104548314413221ec1068685ed485a23282a084c30042c8271f1064e96fc4caa246513aa8900243c524f71064e85f8c16861e5d1858911442ec60d0d0fd2940242cf270090b218c784148616130ecf82a3c442d7009a8c085f8aa0130aaf0b1687cba80130c9d04549efc43cba17630fd28761413421e310ee85efc69ee20c9cadf8c5dc47ecd6bf18b3c8e0c42f2e099129f058fc618020c9d0ff187a4ccee21f6d045494cc42d822ed4a2f8c7b1c5fde1fab0484927c63c360848b8f8c2db4f1e26ef104248246c660e56f0b778c300412120ccd2e7055bc618020c9d0f0d8246c1636347f0fd5831ac12d60c0d0bd5856ec2cf616410b1a90b442bba0bd5063e85ed2f1e30c9d0bb88312412360b1b0635825ac3df61fc705ad94cc49ee315dd063e82df42db16771860087f8c906208490f0d8246c1a360b1b0fd5831ac2cd6096b0bd587dac2dd6175b04ed82f6c2e761e7b0afd8781c148e1ec704cd87e6c107615bb0ebd87bec3f8e0beb0bbd82d6c2cf616410f498264c84e21d9f0adf901c284e317e30fff8580c3c061eff1a3f9dac417ea17350b1a85d0cf622162b064682ccc15960d2ca038c2a3c193a1fff22d88587c16da347f3b5882fd42e6a1635216887834181a7b110aee87c5c13de0c8d055e825e41a5a0ccb1fc882b2a8b630c9d0fff9b4c4ed620bdf0b1687efc2ee21f6d299885774126a1ded0ae65dac618020c9d05a182db468fe4cb1045485dc4f6220935065085774166230b122288343299630c01064e82d0c3c5243310aec91cc4f6220935065087a842bba09430bdc8259441be0cf905518794c167a1e04a398d4cc451ce16a305268794c19ea15d4a998cc2c419460a4ca198c2d0c14a20b9106865b4c63ffe17350b1a9ec442b9a0c8d0bb887db41a5a08a9066582b2c2c660b330b55858ac2fc616132a1887ffc3f4a6a3104d7859e4b8616a31864e8d69c85a21e0d0aee877442cb209a0ae18c7ffc135e30c105fa9e902a863443104b2590c611aa15dca218c32743bda42d133688577290630c01064e87f8c3ffe09090684859045fde17ab0435829ac66de1e930fd5831ac2cd609930af58786c3cb609bb043d855ec2e0e09470be387cec12f60c4904b282dc41a521e293d6887efc2c5a0bdf33688577410061ed9059e87cf43ca566d18fcc881028da30a350aee5eb46163a2be106768233417ea48d106069d34285a30c9d185885ed4147a0c3d13035d34689a230b13268c200c2f6944d1864e8577417aa0bfd0bda523468ca265513aa897d4481a3179f0b1685a7abea36d513ca8825e42bca73510feb8599c13be1ecf0b4b8348cb08173518b16824dc16ce15970ee78788cb0816d518f47858b42e1d7551853f858b4107d65518bf7858b42ddd7951af288268c4c0e08830b61830ac2c665c510b11822fabca31ddd185891144b4a249110adc82cc28ca317df0b16821fab4a30c9d2e28858cc185616c304418981c3e7a1f58ae28c5f8c139616ab0b2e8584c18867b40a228c260c4de978518ff18234ca0a168518600822ec7f020abaa828c30043fc67a9104248786c1a361fab0b3585eac11f615fb05f582aec2ef608870b2082a542cca0ad30f66857343e1a0ca10b1a9164412da0b1ca2c8c7ffc16861eff0aff82b9c196e1f8f0b0f8797c135e0bdf0b3c8e0c42f2e0b31065885e4412197a91860087ffc121216410bd58cdbc3f5664910f0d85c1c119a0c49069482c742d7d6491860087f8cf6221fab0f0d822ec10920a95048482b4c2c82086b0f358cdbc18d6096b0efd82bec5ce97b11860085eac11f615fb0b2087c34121209cca188c5a1c130e15870fd5859ac3ad61e1b064d855ac7f3d79118600859047dde58a0a488c300416860d0d05bd87dec3f56096b0bd58781c190e16411d3382c728c232f0506009c7843d021d7106248786c12360d1b0b8d87eac18d6166b0eb585bac3c0e16870f638266c3f8e0beb055d85dec110e16c7054a8d1fc87c21fe30f099da843cc61665192f8927c2e521d6d31f094f8617a20b30b1f0c2d0c1a1943e1864e87f8c3d260b6d04548a4d48bc259e10aee51786164637a10f295678666be0963124f8d9d2e3c31fe329d09db843c2676a10f318eefc16e26a20bb70d11848ac21fe331708c6041a12166b06838221c2b8e2f74b170dad84eec20b6d3a70573862c820b1d2670cd9842f5574e1b870824244cc21dfd363082c7412d60b0705f65c386180216413070c5eac2ad61fab0eb58796c118e60a0bbb0c7f8cfa421e930bb887b1c755e0c48b5b0c7f8c16e20c490f0d8246c3f560c6b05ed87b1c10760af90f4987c8c14094561860087f8c10921e1b068d85c6c3f56166b0eb585eac11f615fb0f0387b1c110e16c70b2087a4c16da0b1d05f68258cf8c215e30b9187c32f8c30963049a82732d8c30c010f3582d6c2c820a590b6c51186193a15dd349085a1c3d0e09870ac382db43f560c6b0b35875ac3c36170704838326c2ad60c4919ef82122d7431f9d0bef89b743f2d53a1864e87974ed426921059182db4ab423c3f0af155686ee4237a10f298f5d42f8e1fc7041387eac18d6166b0f8d85d1c123622df379083122ed431fe30f09898fc11a61f53054a82aec3d76166b0eb58346c150e0c49069482c72d9430d5b04c397c82e94308bb055d87eac2cd616873f90562862f56156b0fd5875ac3cb660a18ac39d082814320df04b25fc861ab6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178d051e87a8ae9f30c010ff187fb4171a7d790ee487c6c11360c9b0b4d87eac18d6166b0eb5821ec2c8e1f470513829ac63020bc70b2087a4c2d4256790bda85b4c62a21f62bebcc3004193a0a0906048a99c2c82166b0bd5821ac3c8e16271da187eac18d6087b0fa3959e42da61f630ebe8c5442f695679864e82d0c1a86315104be85ed2d4f30c01064e82d0ccf724f190ffd8201c180e0a070fd5831ac2cd6096b0f8d85d6c17760c7b060d82bac3db60c470ee4877642de228670604827042b8261b8b3dcc3004193a0b43375c87ea41812317f058e859ac2e0e1f07053587eec14f61fab0635859042eb60adb042382b04138215c10eec986e63c7217830f2e830f4f2316eb98ee487c6c3f561feb3f8059ae63fc650b90ee487c6c11361fab0635878ec3ff6170704839e2e4c1524f19058e82fb412a61f533ed45e2e63fc60cf106528784c3cda2374a85cc7ea4181267391533833c42cd60d3b04438e77419496739a19c8a0f4164a17ab053587eac2cd61ffb278c8c5fa86730c01229c82c742e0e08870fd5859ac2f565a38a29cc7f8c2ca64f1906528581c3ad60b3aa89cc30045f4e6a39054a822ec15761fab0b3585eac3e361dc90604968e67cbe1640b51cc7f8c2f521dc90f8d8226c19360a9b0b4d87eac18d6166b04b5875ac11d61feb0ffd85c1c3f0e1f3b04838236c178e1dd929ec82c7481d2082f046798f643cda1e9304a98774c147e73d985119d862a7b3349f0ff158f663fc608ed0f09825946e027f00a6ecc7f8c3c36091b068d82c6c3f560c6b0b35825ac2f5616eb0f8d8766c2eb609db05ed830ec177608fb0afd85a1c148e17470f638309c16d60ceb056d820ec12761efb04038761c108e0d47055d8221c16b6167b0ee4832a492b2088d394c91d645e7e0a95155f8299418a61dd92a749cd628eb31fe531ac93c6462fe1f2539acc2a9c151e6998b1acd5a643b3e0a8f05249a6642e921ee704b38774ce4320aa71da18254cd23149598600832743fc6160904f682c74fb324e990f368bf743d2630ef242c89e742c8208f1066a931642bba3737109887944a8b20a3d0f6c5316662a20a350bda55166193a15dd1b9b8346418720803065e5216618020c9d0eec857443d022e5f0b1a859442ac61d630b668577415f2098d0ac687a342f6a1e3d061e858143c720ca4beccc7f8c3e1a29df278c823b42d9a0a950f09828d410ca1762b4ccc2234e5327e98b8ccc299443ce0a9520ccd3c6416397e998ecf87afc2e8a7898a74ccbcfc3cda2abeab4cc7f8c14ca21e713ce82a54163a1653244c5ca663fc609791a188345c14ca21e713ce8ed0c152a0b1d0f09922649e317899b37487f943bde6098a44cc30042c8208f1318c582663ba67719278c8c5fc3e4a15cea78ccd47c3fc57719860087f8ce4325a190f498254c2bda591913ce85904c6330cd50626954643d4609250ffc8794417815519864e87974147a7919859a85ed2b2330a3f348cc3274ec3216830b61830ac2c661fc3190d83134157a6430bb0cc5f8c2c262217054e9f324195d5a198ff18214c2ca6084cb90cc3004193a1fe30678823c419f2164106049b7a4194a1e1304c98214c2ca6239d058e85e3419da21e7046a85774157a4be90bf196fa4442e161304d2876943c5d5be9853785a94115d4be9851f85f8c442e161317038b77c2c860caeb6f4c300416861f251da1885f462fe15ed0f688328411420b8d0bda85e1462a21f6317af57ba6193a0cd504da82354add36c610aee59ba63fc62f3f054a8aafc13260aa506348bf7414ca0c530eec953a43bde60a90ee9963a2a9d30c0136e0858e42d821650ac74c292464861f4934a085894e2820996a074db7044bda1650afb4c232417921dd32ab45dda614623a0f061859da612521f2905949cda2b6d30c9d061e82cf43db1736986248246c1a360c6b0b358266c110e3abd04545d5a63e461e92aab4c7f8c3ffe76a9049487ca41a4a17250452831243c36091b068d82c6c2e361fab0635859ac12d61d6b047d85a1c3d8e099b0add87bec1a8e088705ad85b1c3d2609533cd485cd490d209790fe78345c3c1a37bea434c7ffc80d20bf51bdf85afa80d30a2f0ef787f8c9b5237bf1d5e82c74111a1f53124f8767c154e55a9054787afcc15217573ed4ce8bc153a39df2f80536a63ffe1fcebad4c2834156155a98fc68213411aa1ea2bcd4c7ffce3523abd0fe7526a669ce0c00b8d4c7ffc111a1fcf1bdf93aa4bd5309230ee75baa62e8a6940a754dd084b7e176a9b41091844fe5272a917825eaa6955215df0b1682efa9553082d1cf65caa6c55248a9065f58aa62ee2096d06248786c1a361fab0b358781c110e335f192f5e2a63f6a1db50b1e82f52915317cd045f5c2a62afe17cd043f582a63b9e17cd05e75fca62c9a431122f89e12412120d092e149c8a4152a0aa5178287f8c8c521d7106248246c1a360c6b0b358266c3df6088727149c4a416da096d0f498234cb05171298600822a4163a1ec1066685d343f1a5828a714c7f8c99926449046987a4a8c531fe33c2899dc43d260b6d37785c8a6157668510b35875c41a360c48ae14c2dec2ef61fab0b3585eac3e360d1b12cf83122b0533cbd0606927243fc60b430f4999dc416da1d7106248786c12360d1b058d87eac18d6166b04b582f6c1336084706a387f1c110e167b057c822a4163a08511b1a8233485a21f8304d18794a93931fe30f0985994f0a21d7106248786c1a360b1b0fd5859ac12d60c5b047d857ec64be0b5b10ba828d43d6a1e590b6c5f3262fc61613198289a0a99931fe32f248784c2cca78510eb8831243c36091b068d87eac18d6166b0b7585d6c15b6084705f5877648a92347f192f82fd42e52096d0eb69b704caa246513aa8940242cf253e136a8903445c3a1ecea2a4c7ffc3dfe15ff0573832dc3f1e161f0f2f82f7cd7e209aeaf24c7f8c3ffe1e9333b8875c41892091b068d82c6c18d6166b04b58266c3df61fc70bbd82d6cc8920bdf31f8858b43f7d64499a3f82db456e9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe50bd4877243e362e510fd5857ac4c7a16970bfa87a5af26b1dd3204092d54826a0a0f0b779ad54103d413585479c054b02a44153daa9d9542cf209790af282394423a4925261a820b43fae16670b6f87cbc3d9e22832c1a530d63ece0b370f1f85abc179e45252c1ad5f5414ca1dc90f8d8226c2d361fab0635875ac2e0e090705e398612afab47d5274c8d1e28fab0c010f929fb543b921f1b044d8326c15361fab0635859ac12d61e1b0f2d8286c2bb60a6b046d83124109208f120a28590447be1f211c985fb5618020a490bf1832a454ce16d10b3582fac2f361f5b0eed8791c43ce3b4318bf82cc44f3a0953043687c442b2217d911e3859043f7217ab042187eac2e861e1b0b41831242c2608710b55876ac2c6608b30fb985dcc61697b558b4f820b410bd6b5584169c05296ab0c010ff190c448be2336f240a8786c1a361fab0b3587c6c3b3615fb061385dec110e35910ee48582413da2fdd058e829a43cda4b150f495d95618025c950ee487c6c11360c9b054d85a6c3f560c6b0b35825ac3ad615eb0f0d8796c11760b7b0b838286c2bb61f3b0483829ac11b60bc7062482124902a08f12c0a910546302164111ef87c84ab2a49250b3688474163a089d29ec82a54502e1edf041687d9c166e5194aacac7b7c105a1f67059b878fce52a61953bfc82a52a32b3dad0b57586563fc60b43394a82a54852a1f25059887a4c1a1a211d0f8e8f6b419a608790b575ca56c30a096504a99cf62852b0a950fec87d62b92b0c010ff18a99c2cd6179b0bbd8221c2b8e16271ac89a4549d321fe53c8a90c4466de160904f69205414d20b1d0f0d879b43f561e930afd92c56ba2a25e70668878c42c8208f12a8a57456193a15630b69825f42b995515864e8577413aa3736bc8ac7b7cb22b082d065f5a45618020c9d0ff1859b4864a75f9155f8c5fc163a08490f928214c13da1e1b048d82c6c3f560c6b04b5823ec2d0e1f9b0f7d82d6c111a178d2d0c857042daa30e6a20ac20fc105a0b7eac0ac5f7c105a157ea40acfd04180170158adf85d14ebca1e7937f2877bc98816fe5840085f8c3d2a09950fb78557c2d3e08b51c8787e2c18960a4b0b1982ccc2e6616ab0b15832ac4b7975e58f6f8767c3bde79e4a2f2d4f64152979e5ab72833c418921e1b068d87eac2cd61f1b0ee490c942cda4e9904928573aadcb5d250b3c825e416ca4ce52492859b41a2e46650ee48a99c557e166b0f928c5fa99cb0c010bf199594d2ca16030f01820bc2b5e17430b1582ccc115653650ee487c6c19361fab0b358786c14d60c490424823c42c82318104849d592a6cb2a67274c85b442cd61f2515578c9bceacb1d6f184e855facacb167904bc82d94cf4a69659a188345c8cca1dc915338cb9c2cd61f5b0eed85dec110e1e471cf38d6428ccb0c01064e87c6c19361fab0b358786c3cb60a6b04c383124109208f10f7885904630217c1048482a842e2e1d970fac8c27414c616190b95857742c660abd0b7982c2c642d67a5a1528a99c9d3232e70b3582fac2f361f5b0eed834ec110e1e4722d2832942e9e1e6d10f382c728b4b1f251da18254c2bda0caf0bf185b4464de0b31053488f1c2fb20a090fdc8210c2e866aa50b0985a0c147d6aa58b558b1cc2c66096f0b959b492854b0c010ee487c6c11360c9b0b4d87eac18d6166b0eb5823ac2bd61e1b045d85c1c2bb60907053582f1c1892084904788590412121f21055082cc412a20caf30c2876e42fb20a94a192cc5fc164a2abeae92c58dc6a5d6d258bf18278c788e0a233292c5e8c5a09452585e788a0c2d5d5925841083084130949258b068d644516e353519a88997afc4b162d045f578962e6a16373112538963c1a381f1a9a8a2dc2cd60a6b068d898f4764e15eb1b0e88e42c44b15bf3a1250896193a0d5b04c38ddf4cda233faba12d3b146b22166b05358306c2c360d1b0edd87eec14f60c49042492f14bf8b0c0104788a99c2c821dc90b5087c6c3b6a1fab05c68841a978b0c013ae2967142c8216f10604877245ca217f91bbe5d716b38a0c01064e859042d4278a8ace2c30043d0215c11ef6876d4166a160906848967c6f66296ca762c300417ea0c0d0f0693764189208492e628582412121dc9064d859ac14d6395eae62d9014830a624529a28be9c968a2283060087f8cdc8a17a906048bcfc557e0a950629822ec19761fab063585eac19d6081b0b208a19c13820d38a5a2c28243f4a3478a9a2c7f94124a0c0120a29b9143f520c09392287eac2f561f1b0b20827046efa166b055d8301c110e3f1ea0a2c2824173221fd0ee45b91618021dc90f8d8226c3f560c6b0ff58286c2de21e810b845c9163ff6170720cc58916180208f127c283024ebf2164105c685eac10d6156b0fd5831ac3ad61e5b043d85eec2b0e0c9d336885774166a64d0a7c2c30043b921f1b044d8326c1536169b0fd5831ac2cd6096b0eb58796c11761707050d8576c120e0a6b18c08236c178e164111ef87c84c30a3931054a58616850a1fe2a0c2c7f8cb90a77f9274c877243e36089b0b4d87eac18d61d6b045d85c1c120e0bc7054a90a162cca53d912ee57216193a1fe305a19d4143f5217a905d492c14fff20b1d0b8387c1c3f560c6b0bd585d6c13b60a47049d8a0f42bb21db9065287ee42afa1e1304a152c16193a1fe305a182a545e7e08bb0f0987eac2eb626c6ba82c300416861dc90f8d8226c15361fab0635825ac3cb608bb0ffd85c1c3dd60a1b0aed87cec120e1647046d85764b80a0a950fd2859942e121f21193f99b4412855c058ff187f949e3249a91cda82c72c80b34310ecf82a3ca2721fe532fc8233c2ace1dd3041799ae2fff34539278c8a0f471021ffabbfcc7f8c19e273f915339d7e42cd61653069d83292e7f31dc90f8d8226c3f560c6b0f1d85c1c120e78b8bafcc7ea4565e2a66b2fcc24943e4a6a7904789d3e483f21dc91533859ac62fd41f98600832743e360c9b054d87eac2cd6096b043d85bec128e0a6b067d8261c2c82088d0b5097ba42f6a) (ReplayFast.packedGroup 6 0xabf0600823dc2d5a17e137768344416221de7040b82cc458023a950af55bbb6193a1fe30edf9a3b42dba1edd068182c0c3e06095d0fae876bc185e225d3ad6824142cd60a6b0b0d8346c54ce7b0d04249205447bd68ed86008327458021ec70ae382f1c3f56166b0eb5857ac3c361e5b0b7d8251c2d360c491d7a85dc4c41a0cf10ee4876543f2a0b5d0b9785b443d460cb10b0e85e328adb696d0f629ecb411ed696da5369ecb482d9716d86ad85e1c180608d8a0b6c23dc2d5a0bef04cb85f84157e1e370eb3826fc173e1dbf3536c5a3ca8994a6dbd9693eb4ef5a0801069b85efc2ece167f04c787e7c3fde0c7f0acb9cd342fc216b5055a9513418aa0a55045691b342d021fd505df53eb619ee77adb9a693f32af5b08550b5a87e2c149616330b99828cc12e61673335658eb63b5e75ad06175f6b63fc61fc5041282a529b5b2d7d05985d6b62db64b0d0b9282e44127179ad8f44906b4131169ad86008212418923f1f2746586b617327ff4a0d6c200414920a710f388dda29d5b768d30709b834ef9966adb79687a228d5b0c9b0fad8776c15760c0706838221c3c8e54ad2656972b63b926cad85328879a995b08c90b9291792a95b1fe32a8682c743c2616653146823b2915b0a6b113a91732a15b0801052485fc471517f2d8bbd83434c1e96f2d840082924b65a0988ab96c2ba42dd216173d96dcd34a7995b2d8b38886346ed14b2d840095334925a3fb50b55826ac2c660b330fc58772c2d6a0ab5062a829542cba08350b40524b610027f4d0b5a82ad418aa0a550b40820d42cba09cb0b19830ac2d860ac30b4188c3ad45b0a6b13a1528b6100209792a668c684c85a7f4d28e685ad4156a0a552a16c24842d01642d85f28fed42d561dab0b19822cc3b661f8b0bb9858c4156a0a9106488e3829f9b08550b5a5df36e942166b06038221cbb997bcd852482a0c60823361061485a42a79b16b538a6831548d997dcd8fe182f8abb9b0c01143e9d334bed208491f8f913d28b9b17ab0ab587eac3ad608c70ac398332a39b66cd101a825cc3ae61633059987e2c18561dcb226059b36e09a0a30a366c28cc1a661f330b1982ccc11660c2b0b95826ac2f96165d3ca68278a999b17e1047b5d3362b5a4a20aa66cce3c2d0617e30699887345d1e0b3306218a8baa19b1637191758336155a32c12f465fd362fc61f8b06258e43c2c660b3304e585aac2c565b4d8b6182a0c2d063236b9a6c7e2c18960a4b0b1982ccc2e6609cb0b55858ac195609e327269e5362fc61ebd05d1898bc2e85714d84008b1c42d6a0ab5062a829547ef21680a726d0fd42cb9764dafb49e2d2ac9b317f0ee4599363f2208b10b68829d43b9217250eb6822a4113a09f50b7a8760c3b1a1dd4a626ce17c6879744d85bc82a9aa89b5f693c9a59136193a45f50401822f410e9684d8b419f0342c25704d8ed982ecc3f6629f50b1982ccc116609cb17065de36d71a390f056182ad42c561dbd1e9a5ae365f9e09bd1a6a5ce362fc60bdd1be785972871b6d8d05935f636c41a0c48aec6c5714b6e96d8dafb4978929b1b166b053594632ab1b0c010ae38ce1c2cd609e10fb08e3e2931b15910b205c636e9ea1f1ca8c6c300416c216e10b205fa36a11a1dc8af46c778ccd1a0be2a746c5dc489e9768d85358a1f4d941668d864e87f8c114617230aee8798c3d25728d8bf898ad2a51b339313a158a362e4a0a94a146c98bc19857c8d854b878343d3d6c8d84e085902991b5cb50b6c5d2362cde1fa50657592362bca37f11dba82b0ab11b0d5b29065a2362f321f992a5a5c2364a5a0c96a846cbef43fc5608d9d538d4d2811b167904bc8203c3fee3af5048b85c9417225c4106ad5ec3616860d5b0bc38bad2961b0c9b0eed8772414ca16d10fdc5f4368be22c00ae86c32741ab6098719fd87d62aa1b5bf505328ed0a8a1b09732206858cc15063fbca486c7f8c1936169b0b35875ac7bc20bc73ab45b8363e360c9b0fd5859ac9419660d966f831228c1b080105248202415527768a506c796c118e520d84c39d082c41b2a670bb887722f81b1fb31666822cc1886092b0561550362af21f79058b5103612e61d730b1982ccc18561dcb1cb35403616d20888b006c59ac14d6287cbffac7e942f095ff58f3682c7413da1dc90bb899da4a66147f5868d829ecd1e95bf58ff18326c110e15c70ee48d0d4163943f58bf18278c17ba321b06a985d0aebeb1f8d0ba687e22cbeb0b790bab517d618020c9d05358356c14f609870aee8f7b417fa1fb50f1a85df42c821dc1056c55bd62cae5af5257a9ebd613ca5974ad7ac32243dca1688a57ac21cc14e616730b1982ccc2e6609cb0b158292c898174f5b93a87f8aa9eb1f792fb49249289eb1dc9060485902b1eb1e350b205a3d6a2ea0c49042485dc4bf8960f58ff18326c110e15c715f087c743cda096d313a59dd6a2ea5b74a3bac218c2faa094cadbaceab4415a7e750624821242cd60c9b04438af843e3a0d290fd487722aaeb0a350b1a8577415aa1640acbac2f947f6a16ab19bc89e1aa2eb0c010670877842c817e7584c38331cd0e96e758ff185a1c130e1fab0b3585c1c193615c715f087c74e4eb1d6d0ab6989d66fc21dc8a13ac5f8c14261ee70b5b8e75476ea37f0aa3ac7d8413c21640a23acaed47f1978758fa4859c462096875864e9bed4603e0be30fda821d43afa173d0aee5bed6609a0c9ca7dac278c10c63530abdac29242dde1fd70b3387d22b76b08fd057e8f85c936a2bbb049187a3c10fe165d04e58572c2f9616330499822cc10e6170b0f999fad2936b61b5067b828b4177d61b58be6878b415ed7eb5840082924f56a5ab504d8856c415ae332f06425ead612460b66ad5ac248c19ee1e6f05df87fc4856962b584b885a02856b0b691f9887a22b96b0c01064e8316410b254b59eaf85772c96b08b30f998fcc2f16b5e253c9a82fd46b22166b05358346c189208492d9a87f942f5263350ee4820343fea2e510b6f56cd6e66a0a951b0e8a90ae66b3b271da887b7ac66b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f270f635330e3fc60c9b04438b704175a17ad048e5630e3d8a5f82b461c5f8c2e5608ab0b1982ccc139616ab0b1596d3415854f4399c3832baee875d43118389e0cc0863d26bda1c3004193a08752aba87ed2e687166d044e85c1c3f5616872ade5750e4f062c3b1d538cd42ea872c611b688e184b28545438bc887644740159439f9896a0ad2870c230b118a9fae287163305198fcc2c2871fe32d2182eb42f5a664333fe834742e2a5b02b321c3254162a5b03048e5690ee4860b152c018b702e4875843064e5490e15d21ec504245090e121e178f0b2782d3c191e0c7704079180c3d8a157917235610e8c065a030b3582ff410062cd4b021c75b4113940438f8e87ea47ed95f83aa3e9b632df07538305018579c136e0a4f058f82d7c11fe0bff059f9ce0e181a4e02a9c1dfff4e00620352d4185684ce821d67064e87f8ced06698304ee87c4cb90569838600832749d061d9505ca82bbc2cbe175f36018567a9d0709bf2e415da0e18020c410adb828dc181a5c82ad41c2924146225c10ba887d24e5fa29c117c38f912b9070c010ad09820c176216c90f6487edc146e1e570f62895b42cda0923069b5820e3b7e1fe3358182eb42f5a178f0b7b85f3c1a3a1ec505bc96c0ec67a0886b581db40c121e0c8f063b87fdc8c061ec505bc8b91ada076e030fbb857bc139e1ec52a3e82de4867a69038b3582aec1a0e08871ac8994f43e3a1eed26565b80e17de4e03a1de9180c2cd60a7b3f7e5180e2b8e7802bd01ce4d42ad55a03a7de90ef458021ec70ae387eac2cd6087b04c3926f2d8071db5043d829ec3f56166b0f639e00e580252bcac01c7c6cb0fa0c9aa401d0ef4abf970038ed98db44c007163304e58be1afffb1d7334fe8e182dffb1fe3048785e3c169e38deb3fec7f8c175a17ad0bc7833fc2dfe093f058e830342e0e08870fd5859ac2f5616872cfe557f6a8fa52bd373a859acb3fb0a7b3cde5a7f665622f86a4fec20042d02234d0eb0587f62f720c15063c5fbf6130e79bcaf7edda34e9426e0d3a66983842cd6084906248301c1a0e088714cf5cbf610020a490ee585f2c166608b30eb987ccc3e9229c10b40593f613961dcb0be5858cc166608b30439875cc3e6679aca07ec3004193a0d1b0b2d8356c130e0cc72c468debc109215dd05f1855e43e7a0ad9055082e143cb17d7d8fff905f43dd2160f0fc78313c129e088f043b87bf42e1e0c0d04d6830443d8a627ca0bed09f45f0e5e7d8fff82c3c19de1e5f0eaf8237c133e1d770f7e87b142d3e0c0d0608989f6a8fa4fbca13ec7ffc5f0e1e5f0ebb87bf4da79747d8b8a951f6112a2c010f638571cb0fb1fab0b35821ecba79707d8b3682d54113a0875115a8221abf7b1eed04f69fa329f7b0c0d373a94af4877a166b053d926f2b77b166d05aa85e32977b1fe30fe982f4c3d2563bdab5e90ef614d626450b358326c2b8e74f515f0556f616aa3bed16d7516f62d8a660cbcdec3274ad7a660124dec3004193a08750fda85d543eaa5ebdac7a85772dd7b08750fda823548da156bda69e83002cd7b08c504968e012f57b51750606829ac2cd652bcb95ec326cac9952bd864d8221c2b8e718d15f0572f61802573d0b4f9dcf4ed1a74cd3a509b8342cd60849062482fac180e08871f8f9e44418121f211bcf87722ee7b1efd239e55cf63c1a608d271251cf6db1a544cbd9ec23143dfa6fe4b59ec7f8c110e15c712ee54cf66702633d8b3590cf614f65d3cbe9ed51d418015d3db2268ddf2da7b09ad0b4f534f615c20be10b20554f62e4a1dc8b29ed42346b21453d85748a334cee9593d8b838221c3f56166b0f8d984f61a364feca09ec200414920a310b1883244152230acab1ec7834132d663d8fff8283c3ede503d0b0f5a8f63b3e0a8f2c1e5c8f63e360c9b0b4d87eac2cd61d6b04638261c178e60ccaa1ec3004193a799d36ae85902b07b503d17825a0f65ab20c2aa41ec786c2d364feca81ec77bc97b9603d85bc8233a807b1f8b06258292c2c660b330b998272c2c560cab0b2e88da415856bdd913a8b00297bb163731ee5cf7612f209612b7a58f76945a491d0ad082fbcebba4ddd8fbc8e932ebbb09970b74878dc3ba669dd0f629fc72d3bb40810646876fcb5b951dd8b7d87bec13f61fab0635859ac2f561f1b048d832ec3e0e0c0734d656b7618020c9d2dae87e0410820d11058885c443bce0b310af5877ac17d61fab0635859ac13b61687056d8356c2e8a2a0f0b3c8269c2d4e6f5da3ae857743f3217b933aec21f42db1475d8b0c96da43c715b5d855f97572d6bb1fab0b35825ac2f560d1b0bf58da9c18915d5da2ae9fc72dabb17990568974342db2087d043c515763e1216ad04df97972d2bb167934ce876bc185e08f13ad68a54418915e5d86008327480ba0c3304198b004b53a68ed0f638271c2b8e0bc7059c87eac18d6166b0eb58786c14b6169b0624821242ee2620d0ee485e0416ba0cdd050487964f619405d85cf9a9b2ff3b17d3160087b1c138e15c705e387eac18d6166b0eb5857ac3c361dfb0fa39ec342d36084905cc858242ec61dc9056682e44183a0ab0bccec28642b220d38b4cec30042cf21daf06179d6b42cd60a6b338e9ec32dd3b0c010558832c419a21f210ee4878a42f115a9d8600832743bd20be90bf485e3c2c9e0b4f0bae82b74f61a166b064d8776c2b8e2c011a97859e4811a080f0ee4829942da21db8bf8ec23dc58e254cd0b7291c72ee3b0c01344683272ce3b17990b2051c7658e21e610519834cc8d9a16330599831542d66094b0f25831d4f7994d1d85a196da42f05551d85a1876e43f721f9904a15647614321591051c52476965a0a790b3c857943bca16e52b96915b4142a17150be9830cc10660bef0ff19ecb4efda0a17042b8295c172e0927054b8245c2c2e1e9339a687b1c2b8e0bc70b5a87eac2cd61d6b042a8786c14d6169b0acb8a1f49fdb16ad3ec65dfb618021fe32ef682ec42f621ec90adb87edc3cae1e930bf087b1c755e1788aef6d57b4e69a16b5042a822faabdb) (ReplayFast.packedGroup 6 0x9cb0525987cc3c821d910b4082ac43faa15eb0ef582fac196a1fab0635859ac2caa1e7b0b43875ec1ab6165d053a82af46ba215dcb0f9d2bcca9e617ed0ab69dbcce0e60ab0bb79c57ac794e1fab0ff287c6cbe662b1d0ee452bce2f220ab10af5877ac3f560c6b0f3d856ec3af60a752f39553ce18021fe33eb997ccc3f5615eb0f1d822ec2e0e0ab10b8e821a43b92089b064d831ac2cd60907053582fb4a7b216410f0982a5411421f2114ee8821afae70c0106589c6cc2bd61deb05f587eac18d6166b0bd587c6c10360d1b0b20877242de20c090bc4579ce193a1d6d0bc89c4cc7569567384008292413621db10b2b85ab4115a0937059b9d1cc2e5616330fa58272c8eea3530ba39c5f8c13c64fb5061199492f0e760733439561ce7e6e4080b439c7ccc5eb2358cb839c7e442b9d5073a81e828fac0e70a330f99858cc11660c2b0b9585f2c13c635b305ee882a2f7671def054787afcb3654bb38ee9909d473aa0c2b0b15858cc16660a330695829cc11562c711b6a8278af367683d0461566ce2ace15bf379987b7ae3670cb10af585fac3f56096b0f8d8766c3c0e1ec70b5d8321c2e3a4ab30ee494f6448694ab3863487ea4416952b3860087f8c2f561f1b0ecd87b1cbe6616410ee487a4c161235a0bc59c2fec2ff61fab0b3582faca1670cb10558902ce3b2217912f99ca49c18016f33ae9987e843cc216370ecf820042d020d330f9982ccc116609ab0be58fed45eb23262ae99db34c2c6e1d9f0ee99f24c3ba657e2a299d4a8c147d793385cc87e943f09693384e28a97a92671ea10fda5c4ce3baa0d3d04fa584cecc662906a099c5e445c217e3392aa87cbabc670c0105d887ec43f6e7a33069b598ce3af646339b5082272f467166d065682d543f1a24f915f0548ce18020c9d0ff182044a7a63a070f49859ac2ada0a6b06ad8261c2c822783056885e642bd61deb0fd5831ac2eb609db0f3d875ec97a615d90edc820542db266d1186a52f4e3f220b83148e54f4e2cca0c01064e82044740e166b05358261c2c822783056885e642bd61deb0fd5831ac2eb609db056d876e410f215d90f21908943f2215dd0b0a8760c2c320d38b569c272c3b9616330599821cc3ae63204be69c29ece6855cd3851f9b34e2fea6a3ca669c227463f21707064387eac12d61f1b0bf59234e19620ab106688f922c1a709c537a95034ef92608bebfa9c571c2cd66a2cb7a9d31342e9e3a070b35829ac1ab609871c338cb04ee3a16d8b9a9c7b1c670e1fab1f0350d4e14660d330b1982ccc10e61d7325615554e10020a490fa1909d41856162b0b1982ccc14660973053982624d1261e88b729c7f8c19c66c2332f18323490a60bad0fd682e3c2f1e0a5f047f82bfc4e8652a30bd5824fc3f5617cf04dd855ec3f2209f50b7a8760c3ba94853864e87f8cfb261edd05018340c16061f0304f387adc189e1d5f0bff857dc4e8652a304629f24c14d616790b3598eb2fb274fe30ecf82a3c743217e3047b97a4cc3261e030f7385adc167e17f5324695eb2c32752a3061b8259c85255e938b3a9ca4c4e860a6b0b358571c952617e705db82ffc85254a9396009424ae52708a704ab8293c852770933e49c200414920c230b118881c67922f591d028afc454b2689384b8859c46ed170938af29768aa1271fe30bd5829ac877a1fab0b35826ec2af60bfb0b8385f1c1936097b0ae3876b4b0261d6d0ab6877243d260ca904a987afc9c2615e5052485f8c184616130b55876ac2c6608b304398c5142ee627870ab387d229c2717e326098278c184616230b098881c2ace16370b558cf242c661dbd1d0287e2c151a0cb4a609c29242e5616330ab3858dc12e67874ac09c7f8c2e3a09ed0f76829d43b921e931d5a8229461621dd4a7f1c231411ed77e3a85687a22afc747e33af19b78a8fc7172b05558c4142c6608b30519825cc3ce637f10f44942b4dbc708bf0596832faebc709e30431892a2cbc717451d0c9a78c151e68e2b4f1c200414921e9504ca87e9c2bae0b0f052f8757c11be179f0ebb832d44e861f8b0525829ac2c6617330b35825cc2ce615c71bf887a2413122c010538983d43e920b2d0ef88217ad1c717e32b318280c2c061e030f7385adc149e08ff05ff85674182609f7381189d0c13c617ab053587eac2cd615eb0f4d826ec2af61707064d825ec2b8e2c013f3182cfc2fea17433246830ac2c56163305999fc8afcc716752151859e42b5e664d04175598ea54642a30b3c85794fd465fa329318559cbb4552638afb82fdc2dee0c77053b859dc4e8617ab053587eac2cd615eb0f4d826ec2af61707064d825ec2b8e2c01332657e8e12ae1f370f5b82edc126e278713a1821cc3ce643bd0b19822cc165a09cb05558f11c166d5da38bf19c08cc9fa34a305118584c72f609ab0ed5858cc166608b30439834cc2ee679acbf51c7ddc2c7e0c37064787cfc12ce093f0b9f9c08c4e866d250f1f82cb4672552a38bfa8559ca07942a3854785f8c9e461f9d0f7385adc2b3a0c131cea827dc84ea0c2b0b159c08c2c660b3304f19fc8e14660d2b05398db529e47492313a185eac3f56170725918267cb0467940a591d8c8c14be1d5f231158c8e3fc609bf231182eb42f5a08e70f9b85efc2dee0d1d381182cb4da4a1e7ea491c229c12ae0b0f063b8288c3c46220719e48bd64740a2a5915f8906b28c470a6b0b35876fc8c061d9f0ab3823dc117e0b2d065f858dc90456c238ee6824b44f8e15f705fb85bdc18ee528cac11ddf0c102266c2a411db494e047172b05558bff42c6608b30f34828cc3ce62f06bbe1c5fd4cf8557c3840887c3acf8708110f6f51f0e2fc62c7313d9829242fc6172b045582aac2c660b330459825cc1616168b0f398dfc41446161304d287e8c2fca16250fa4857c4151216f90b4257b0e180246c3064e53b0e186e17f50feb55b0e144623fab361cb71c2dbd46c385f48cf52f587724329618a9d2d58762c32b9e52b0e6fe24474b961c30442e4d52c38fbc9630ac587171516008d4d41092)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f52e6d8565c3ba66942a7edc300414d60d5b053d8261cc89a16412b4d924cc15b173dbaa209076aa7b70c631e2d58f6e100209cb0ee585f2cd5a616330599822cc3b6608730eb987ccc3d1216810524827c4d9b61f48a0edc5f8c3ba65da31bf8825cc3ae617730b1982ccc11660c2b0b958772c3b562bb2a96dc21cc7b76163310dd8c86ab9b74603153a5b36e10020a490fe4831c46cca1fd0a26dca35c95ea66acac6dc5f8c827a684d14fa5c36e10020a490ed9821cc2c620a3104c487a243f921f410b1082aa44b417b5b8439829cc2c660b3304b982ecc8279635b8600832743b2a0b950eda87a7a9ab709570f078293c1a9e0917063b825e416d26c1b28ad5c56e3ba6615aa8adc774c82b5615bbc398fcc282b778731f989768abcb71dd32ed15b96e2fa26f1b0b479596e18020c9d2bcd87654172a6a5bbe4687a7c3ef20811155a5896e3fc21db5155a821ec18f60a7b0b3d834542ef21fab0635859ac12d61f1b0f63833ac17d6088715f082c6c3e3a0c4906948b1d2af37429b068a87b7c3c1a081135cdc3004193a381f0b35829ac1ab60a7b04c395a6c9b3708750fda9e66c3b8208bd2f5e5e66e1802619b066c87a842c81719b840082d047699619b864e95a6c10ea1fb5066c82b542efa15dcab4dd98041939669b8f368f2d28d3716792b615ea6e1a662961210d5aa6e813616eea54dc7cbc2dbe1d792b8d58a6e813617dea14dd026c3dbd7c9b8535859acca7a35910b328eef2a93717e30b018780c1426087f04fb8774caaa5709bb07a859ac14d647f4a04dc78343ef20811299e5bc6e2e6a15bf238d5dc6e2c1a4602ab8dc5834877a7742a38dc7afcf637611b178256c6eef1a268f05ee8b9bae6376943150754c6e2cd6631b853590c6e1ab609873c8d5746e12d61dc6b68dc23a42ed21dc8ba8dc300415a215b9159e85902f23716d93b8e87b62d2370a6b1136859ac1192333cb08dc5ba4ec360bf50b068559ca0e54e1ba68e950f2ec377c1b22995586e3f4a35b4b30dc300414d60d5b2e8687d64157a0a191d2e82662c4372c712ed15086ecd5617e2be0dc59d42e8a4c1ab60dc231418ed4c1b8ab38759c3c6e5feab20dc7b142fc21788bc0dc3274803615dd0fcc876e4c3fa081533ae5006e3b0616190f1c57faefe960a790b3c857943bca0b9f060083274abd61de905f48783c121e178f0bae82b74101e75eb0ad09d92aebd7558b1d03557ae193a1fe3055f973ac1a060b030b8187c0c2d26095d0ed78ca44185e75ad0b35829ac3b7627430558877ac18d60adb0ebd878e413ea1ef5050c859b43ba95cebbb5598dacf1d61dc50f6b85f84bb461576bc75c9d0c2fc21ee10bd5829ac3f56166b0af587a6c1376157b0b838326c12f615c729b58b004e6d6664d04979cc2ae6d708cf398554dae113e730ab1b5c32743fc67a6b39a9909ac176e089f06ae8237412260b1305d7858bc740e166b05358356c2f0e0ce3060082d0cbb460c0322a587b145f8e7b0cbd35c30043fc61fc50412830942e26412b0697509aef166735333858b004c1a6646b351585d3ac8d70c9d0ff187e441562748b0af5877ac17d617eb0fd5831ac2cd6096b0f8d8766c2eb609db0f3d85a1c16d6081b04cd82b6c12761d7b06ad85aec14ea69cb3be5855b43ada166d3a7a877643d261dc90f32914ac14322e312c8e878e42bba16150fba88ac2ed5715a1067194aaacd570a330f99858cc1166172b0be58fe1c40f152ab8edf832743fc646cb3c9585d3c1a5e1f913c599cd4cce16748b0558857ac3bd60beb0fd5831ac2cd61f1b0bad879ec2d0e099b056d875ec1ab61dd9053a9a72c2ada1d6d0b369d3d43d261dc90f32914acb23a0a191718858545da9452baf999e72af2570c010ff19a8ac3f8a0825061285c4c82570ccf0fc882ac42bd61deb0fd5831ac2f5609db052382b6cc1956a2b99639e2cc670e3a070b35829ac2ed60c1b06ad8261c4f0677430af5877ac3f560c6b0f8d8766c2eb609db0f3d8266c15b61d7b053a8573cef971fe30fc89a72c2ada1d6d0b369d3d43d261dc90b3285b4414d279cb17e8828642c2a1d890562834e415e237ecbce5d4acc563a1dacb4e5c30043fc616f50b8e827d417061e930af6877242e4a08a90ae08763495e546cb850a824542fa652cb0fc890b2c156152cb8ba78333c5e8d42cb860087f8c2bd61deb0fd5831ac2f5609db052387b1c15b62c010612834bc199e60cbaa8e964745af97f4b855f877bc88961ed30b8a822542fa6083338a58568417de654b31a582e7c8695634b84df9192a86971ec705e38dd543f561d6b0af585a6c91a5654b8b279bff28a971fe305fb857dc3d25694b8f5b82edc5801714b8b1b9852aa297177104545852e17de0b9f27258593cec966ffca725d592cec9717e139855592e137e724b2325c76fc58017a4b86008212445be4a4b855087962e4971ec705e38dd549e861fab0eb5895542bd61e1b0b4d9ba7411ed444bb24585684d916778b0f6b8243c15de1f790ee99e1cc58e215770f6290c2aef174b8b0baf82b7c826633510fbc8f64415614b8b84df83004193a518b0ef482fa4169e175d056e9180cab17166b06ad85e1c16861f791d7a83364138a0c02a8c5c76fc877a4603373a859ac1ab61f7906009334cee86748b0eb68764466a21641065882284d2661dd314dc9642c11ed6c8bbdd9961ca99171725051c5d22e15623f5526695922e19c61dd3298582fbce1160b9f20455c22ef76615f70fbc9b02a8117168f0fbc9cc2cce16089d0b36858dc9615670b8b838321c3f56096b0bf5942ca961740d3047b5cc2e3dc26e52a985c7c2417de4d0aa185df6b411760abb35ae85aea9a1709bf0fbc9f02c173e720b0bf09642e18020c9d05a189a042cd60a6b068d8356c2f0e520b06ae8237418061ec5292185b643db20c4905509b232e4170b4f2f615482e99a61ec50eb692492f8176c0b0ab39734ad817168f0edf823dc173e0801064e85ab4115a08bf0bf087b14f0e60cbf0b1b8559cda4a172b0655858cc2e66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ee7848b9bc6caf866ffca773dcb9c2b4256bd257391c6cd5ce287d0b0b5ab9e118a7786a573c9d0c2d2d72e7a67387c249fda339d378d9e19c3c1a6ac2a673de39c2c2e6f1b0bbb87834a8f978e784629e1cce1ce2c713bc35c39e3dbe563d2a3e5839ea8fa40e78f068ddf4ad3616d93b8e82c5aeecf1e0f047787c5cde366a9abdb3d759c3c1e08ef21b3825dc16d208c5200350d9e50fa4fed32205759eecce51a738b382e7cdcce532738d39a59cef4e0c76b4b3d5af450fa1776b8b3c2e7cdcce3af52f3385cd4e8cd5e67a9939e19adccf0b6904629768aeccf15a1383382e7cb8ce3f31069987ccc5d1e338f0599822cc135617cb39c65719e90ce78671d7a9d19e88ce1f7706069e6f288cf4afb2c615e19e3e1e177727f68ae7290cf7b2718d05c19ed1866ea8a833db96c850e1f090adf9ce1c173e168f31d35de9e3e1e6f8306089090a8f4f159f060896e9e181a6c02b5d3c7bc43b460b9904c2821bac74f7e270f5f95104fe4e163726539a69ce34e16970f6283034182254a6b4d3c5bbc182248a6b8d3d2beca34f54cd235382f947f6a16ab0ed5858cc11661db30bb9904f28d4f17e324bd880d412e617732286858cc11660c2b0ed58919ab94f1ec506089a29a994f15a10f629929aa94f3a4d34535929e95f616752b239a29ab14f0c2124fe5a29e9d5a764ca453c5bbc3d8a08cf05bc97bf4ec997f2784cb82004d64e17a10530858dc2d021def3d93c963c625e252eb593c58dc3bde59272993db5ece09a51cd3ee3880d4ff8e4ec70b198312c721e09cb0b559409ab24f0be51fda85aac135616330599834ccff8d7e27b3c39a31c2b427ac72d13830442d2e6cd321e387a5ab44f6fc70f72827949f8e4c272b638a1f492f643bd060885b7a984f6d7b3fe3858cc139616ab2b639c1349d8e0c4b1c879409e1666162b39c685b0aff8f1db30fc593b1adf8f7bc727e3ca1f4182243bd0feb940f4186d7bc7ab6397e1c50fa0a6b0b35983d418222b9ca1e3d0ef450f97dc78400825cc2ae61d730bb9858cc12660b33045987e2c18560b8b0ee5876ac156a2e8d0561826f412420c34a763c5ad4e50e0ab4ab63ca1f4182243bd22dd5eb1e2fc616030f018284c2d6e1f9729238230c2fbe0c2b04959eaf42c6608b3059f828cc12e61fb33b1d5a31e3d8a7a4739a38247c9e8e167522dd97634c07a6d8ca7a3c27bc8c06166b068d83124c8825b478b36988346f66089cb9a3d991cc68d534785bc820bac68f0c9d3b2399dd4dc8e16df373a9180c6582166b1316903f41a36085b06638797418921de334c38798c921a45bcb723c59d44e1a4eacbb23dd934ac8f0b790ae75991ea48e174520235e91e2f563f6d132287eac3f5249f0a923c5f8c2c061e030b5b87e5c11860c2b0b15824ac76ba16330599822cc14c20973062587ecc445e16b4a023c58dcdf0e5f878ee98f0dadf0f1dd3398d9de1e4d1e27cf2d8d59e1e14f234310f62932ecf936166b3ec35ce1e17ea5cdb0b35829acdb0d7d87943e9b284ec996d8784cb82034cb0d75878f4f83044c6b565878f6282e7c2d1e5686acc3c29448d0d6987860083274b11a0b791960903f43bc61e5d05be82b6413821718ab43d6a1ca2ea1edea343c75b42e4a08a8ad43c7b7cd50f4803153a52a1e2ee27368b943c20042c624e3b051850a1e8bf61645068a8e864100247070f3c825e42bca1de50f8b8305c2c2e1f97066285c5ca1f67a9b1a5d9886cbb46719b041099c1e3bf20a88a383d881c17ea5cdb0b35829ac14f60987047b8200414921ebf288387ac413620b4904ab8775c182e4ebb0feb87fd4f37a0c36a883d041c3e2e57faa083c2da43fea080d2903856847e62635b069982ccc13566a3b3503c783c2dde79bd04f75481e3bde5e5ab103c5f8cd00e16030f0185adc3f2e09f70461987ec16d20c2b16ac961ead00f6ffb0b6b87c5c12ee0b692003d66ec151671432bdd5bfee87f67bfb0b0b95fee3ba60cc523e185c5af7f708f705b49056c86f63f3113ba8fed2c7f70c0d392150fee10020a490f58826c4182e16573d7a997ee16d276baa2fddc6ec17ea52fb0b1b987ec3bde15bf2b7d587ee2fc616030f0187e5c13ee09793cd98fcc2adf7099704bc823dc7e6209612a6692beece821edeb97dd6494100152fbaa2097deac5f708010524943ec13121e8905f8857c42d020c710fa4825cc2c66172b04f18318c77d550fb8f39822cc155653db04f157dee2c6e777b0adf975eaeef717e30b018780c3f2e09f7046182da418561633051982314b0f5437b9fda8f9a4e1b55d7ba7f19e9eadaf70a330f99858cc11661f8b061585f2c8981597b8f8783034191d497b8bf195334ccf616330ed9830ac827a16c30bb9914342d063bc8b33dc25cc2d5658dabd3dc265c11ee0b693c3d830343bde70db0b19828cc12e609cb0b55961ec7f6a33a1226d87b7af0f71def3edd561ee2c56092b0599822cc14e61fb331dd501ee118e0ac70fd5825ac2d0e0b5b3c8d55eee1516168b0f45858cc166617330519829cc2f6663bb8f44986ec13117dbbb86d858cc146609730b558fed4b1b60a3ea2ddc5bbccc7a09eeacddc29242fc617c516d65c6ee9ab61def375d586ee10021631051887d046cc96ebb8b1b99aea9d77080d39ee5daee118a52db054459aeee17616e504628585c3bee0b77215d85ddc101a322ea15dd58ecf9774cbb2e5dc59ac14d6453aa65dc2aec110e2be10f8e912ee3fc6653d1ac882b4c6b7948bb85bc828bae17715bf0bf19b8ec2c061e0305af87e5c13ee097905b49e4ecb676433b0bef56cee101a08c30b158ed7416662205186e50ceea9361dd312aa983d42b5e166b0abc9f26c8a7756bd219e5e4ee2b423f3104b0828cc2fbe16333921830ac167e1ff504615b8eecc7608f6a71dc2304a859763b901a904f2ac770b79053b598eee7b615a1251d825e4e2b56a3b9fda9e1ca94770a970ee99d0ec14f20d17348190cf42d2e7a9b16385d0eef0e62c710b4b900ec2cd60a7b04c393f6c8bea569b056a821d28077) (ReplayFast.packedGroup 6 0x6b4f0435829ac67261eed32a758b3e50fa17e12227829aab99f166d143e85eac14d61fab0b3585c1c163a09ed0f7687f8c1936159b0ae394af43b921e930bb898adc2eea287d0bd587eac3c3616fb3afa5ad3e3fc6518d0bd5829ac67261fab0b35834c43d360c9b0ae398adc3d25654f8635859ac12620b9b16d09513a929f7a4f04278793c2b1e1dd30f7e820b4d9a6088f25c7822542fa6083321c75e93ed49e6b7724275a93ea49e624f3927d1054909d524fac0a9213ac49f4c4f0f69822542fa608332ac75313e971e17e12c275513e19360887295b5113e2cd6784f85a19fcb2b09f704f2a47878fa909f1efd22ab5c13e3dfa503d2dbb88474ff1f633719fa8272c3b9617cb0b1982ccc11661db30eb987ccca71d4b8f8b3a859b4d11d538f98d09d8eac71f611b042b50e3e3fc64d8f2ac78583c891d4d8f8ff1833bc891d558fa2c782fbca6ad458f8ff185684a51e1dc5061287b5c163e0c9f060f87bf4105a768f308d8225aed1f21d11573947341a5e17af06a89586c50fa34c70aed54a3ef11e1fe2b147c5a5410ce0d0f05778597c2ebe0c5f2a47c7bf4105a4556a247d4d5cf11f1e932c47d80342b8d688fba0787df4c11e1efd25fb5823e3ace09bf05cf87bf4b81e570f33fe8777aae1f780f0b3387bbc2d3e1fd7041f85f7c2dde170f207b85a5c3d8a7d7d04e58772c2c660b330ed9875cc406a510f257d8af84c1ee48f6a887c568450fa5a830bd5821ac14d6370d0f9787eac18d6166b0f6787a6c2e0e15db0b238326c3eb672b72e5682c72b81f1f0f2cbd83044e0f9740f8ab382afc3ace0bef37fb5e03e181a089d0b838221c3f56166b0bd585a1c14f651752ade5bfde18020c9d2c7b933dc97ee6df70eca82e548f4e1e9ea5fbc32743fc615c305e1830fcb77a0c0d3c5b5b7de8bee55f706a7967daabef59f7217b820fa8bef1ee9257b85c3ab3ef0c01064e9f3dc12ae1e0f05878560417020add0f87965ec16aa2be10b3587eecef4e0917059a9896a95ef0c0d3d5e8af842cd67cd2a17bdeaf4c7f57cf78f6287b7c181a709aa67bc32743fc60d030b8187f7c181a6132ac7bc26fc151e50f6a47bd0ef450fa256ca87bc767c8eed60f78b3596d1a81ef160d3b8d92ddc2cd64cd3068d83454b68e0c48a3bbc76fcb22a4556adbbc20b4166d6b7784168207a96ef160d28c69338411396377af5b91edc3e36089b064d85a6c3f560c6b0b35875ac2df61707051d877ec3e8e0a6b0bed82f1c113a0b1d05fa85834181a1eed2d3b87b14173e4814ad3bca1f418020c9d0ff185a543b2a0b950fca8219c3bae0d0f05af85d7c19be0adf066e82a5c3d3e1f8d0bc687a4c12f20b890ac4833c42e4609cd067c85d8cc35a2a5ca3dbc3004193a41b70fd585eac2bf661b70eca82e543f2a51b734db87e343df609fb0635859ac3e0e159b355b5a6de2b121771174a85b32a36f1ec51cb7586de50fa44b6a0dbc7a6c2e0e6ab6af5bc786c12360d1b0fd5831ac2cd61f1b04cd8221cd56f72b7174a82c72e56f17712cc354ade79aa0b1cb15bc7f8c3c261e6d359e827b43b9208a528a5552de125a471ab25bccdbc902944b78f6292052f16f46330f7d562de2bd617071940522de2f560a6b0fd5859ac2bd60c9b065891c5c15614f378bd58d98480855737860085eac3e3644f4bd9bc55e43d5d5b379c1a8991ad66f1fff05ef87efc2e5a097eb19bd469ca99a31a0be9bc24b42c2d5d378406954dc3d8a092d047b554de125a099716e3953d411ed5937b9ab94d5cf55149378b068bd1ae26f1735209b544de17ea163738d3504de19c65a37053c825e4ac7a6a36bb1bc5c54580222752112518de2fc60953103c568deefae7236b51bd08dc3e1258c2b91bd08dc3e1256472c61508def06e166b064d8221c2b8e2c01307a87c74bf7a49b4bc1bc3004193a0a6b053d8261cad367b430fda821d4936a08d5066a97af2efaf0bf506069db5cac8e15bf0f5f958f4ce8216370ef79469c96ae3f312eebd729c11ed6dd7a64687b629baf0d5b04c38ddf4ad364c8ca2ebc326c157608870ae382a54757a0a250ee485f94195209ed0bd28254cd67976d78b8a8225458021ec704e38571c3b8e0bc70fd5831ac2cd6096b0eb58786c3cb60a5b05358261c2d361ebf2bab856fc147e4b572b1e858dce34e569b1f989e46c2db208f73babd345c18915757864e8233c6efa569b3f0b56d5e2b2e53570b0b52d5e3bde54ccb9abc5c54fa1953578b8a8b0043d8e15c705e387eac2cd61d6b241e5555e14d66bdd3d235155ea0ce1ed3050a824542e2a08951600830cc2fa608330f638271c2b8e0bc70fd5831ac2cd61d6b0f0d8796c19b6087b0fc38576c14760a6b04c385a6ca62e0bf52b8b85f4412f2080d0ffa9a25cc6b616370f5f85a3c2e8a15bf29cb877bcf0e62ead1f989aa1c2eee084922f888b7c9fda1ef12ccb54e5e12b26a07296d9e1cca52e1f090424917c445be4fed0f789eb0cb32f17e32220831bc13be747305319aa942e5616330f6785bcc16160a230b0982694e28209850b1287c6463da661aa94bc3274d50e17773f1982da4c5f61e89218d831bc3de20b9905228aa0c3eb168978ad09825c2d1e56bd0f6f5825e3bae08ef05af8337ceb0e6e6705bb5dc5e16d25da2ab8bdd79cfdce7b16a38bc78a44d4d7b17b58b89d0c132d6b17aa3e8265cde361edea98bc5f8c13867516a18bd5a6cfa2f0c493c8d85b649a2f3c413d255d45e2c6e6e16aa8bc231416d266bd380b9ff1c3fba0ac30b61858cc807a09cb1d1b5f85e143216192b745b85e2fc67fe70b018780c14260a4f05af85d0c1856162b0b1982ccc1466097304559805c2fa20979101a9491c2fbe701704fb945d48be222df3ab25c05e118a3f312c3d5805e3f2e6f1b314d5ff9ecbce167904bc9d79c87ce47e7238d8265a8fcf1f2f0f8785a5c3d9e274319c3950f42c1a4d1ca1f3c5cd49bce09172be18ebd29bcf56bd30735d79e180249e7064e5979e18020c9d3db39dd9c83ce49e78eca82e54152e6f1b352d5079e9dce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x339328c68265a8eff0bf50ab3876fc137e1def0b479b5faa6ff0b5b0b35825ac19360b1b1cb75b5fe173e697ea6bfc5a6c72dd757f8b838221c3f56166b0f8d8346c72dd697fbb3f87734a199717f8be89846aa2ff2c012c9b936342b8d7e7f95538d5f4434e1dc8a73fc77348ebd767fad579237aacff1f9d042e85f7ca75e1efd292387734125a5aaf04fb589fe125a7b3ca13fdcefc124a0c193adf82a5410ca5fbf13a185eac14d61fab0b358336c19361f5b0ee48776417224c8aafdfc7b6477061e5b04ad877243f560c6b05c885d6c15b61dd926455cefe11760abb0fd5859ac2f56168706ad89d0cdbad75bf8fd28830aab7f1e0d3c2f8204419620cd1055885c74195a1f2d278c96cfcc67e08f50435855ac3f560c6b0eb58796c10f617bb0ac395a6c176a16d9062c82cd2857f5cbf32fd5f2fe56f22f86ae5fcbe1c56f20a88a65fc2afc5b8174bf854585a2c2c660b330519829ccd17f3f31312f522fe2af2791ab85fcdfc4145a09730b1985cac13c617a304318b24aee7f0a2d1f9890ad4d5a66cdb13c656cfe17d60c9b0600832c48a8675a8b19fc32c4816675a8be9fc2fbcda7d5d3f8fbe9a17ada7f753f0f8a9850aea7f653f33fe9c90aca7f089530a1514fe13b615db0fd5831ac113658b6b89fc78b45f0e09cb0be5858cc116608730f998fcc41312097131ed518fec96a17cabd1fc5eac755e0849062493cdc112a48b6b11fc3474192a091cbe1fc5c1c3f5617ab2b5e530fe3b3e483f0f748355c2c1e0d0f2c1fd5f7c97be7242a41fc2e7cc07d703f840882a5aa07f0c110b2b580fe17de7fdea01fc28b482b57fdf8b479df7c3c6e156735ef5df7e3c6e57dfb1de8325499867bdf8b35829acad796bdfbb2f92f7e3e2a5a42b9efd8f7c193553df8574823dac7bf166b211250f7e2e2a34babeefc7f8c4ebe65deb6efcb004a6ae15c712dc945d2cbbf0a6b2b5e9375af3bf6f1b054b5677ede360c16b4efcaf1c100149df861085662e3bf0c01265d9555c2cd60d1b0b2d8356c130e631b2921831242db26dd739d756b7e2dde785f0f8b52b7e10020a0104808758446c142df859c85d14d53e699eb66fde37c999a15973e9b98b3c2cda6376bc6fdd93411ed58df853589d0cd3dd48df8f7e9f8948aad50df8f7e9155c125a162d0acb833dc2fc26e5ebbafc5b4414d1575fbfcf87b3acebf1779069c51d7e3fae080d3d57858b4126d4b5f943e829ac6726166b0ae38b004c1ea7aa8b6afc30043fc60bb10bd8820dc1892256d16ea9d86c3c36162d041687eac1a6e17370f6399a6adcbf65cf2c9b9155aecbf413722ab5597e2d0e09870ac387eac2cd61d6b0af58326c2ad6313cb12fc200416d242b5394682622d8bf645f06249a6b4bf5e46acb22fc786cc53e0b1abc2fc5ba48135585f8ff889fb2d0bf713722ab5217e3dfa54b6b82fc774c3dfa6d7b36699545aff3f7e17064e57e7eaf3e2f872a668fcc492f5579f84e58772c2f9616330599822cc3b661d730f999667ac73f1f650572827947f6a302d04d5876ac166608b3069985dccb33f3f31209e5a67ea33e16df257d9b9baa33f63fb0f979a7bc2cd64afb23015ba7e18020c9d0eca82e542cbe175f0acf96e9c3d3d6a9f8b3a97bbc173e1d67364f58a7e3f56096b0b4382d6cb75d6c9f855f832bcf9de15cf34f7859ac13d60c9b0bcd87d6c3bb60abb06038341c110e1e470ae3826fcf7de464b2f0f876fc18021fe337379a47c76860a950f0985c942fb20bd9395e87724e3323f6f0f6c87fb43cb6279d13505a47e3fca16650532954343b927e812fd794f62bc3f0a490bf187f8c3b7e2f8704e58572c3b9617cb0b19824cc166608b3061587bcc2e1609ab0f99904f49fde0aa50b3282994e91a1e930ee48264c179216130fa487e8c8c1a72fb1416826129fdf17e31da196fbc12a6084321465efbed3fa1d72adf7c30043f720bb9054a926a41aa208a10b9282ea410d20c31042482c743e221e1b278c8fdbc4d4169ef98138300293df17ab0ab587eac3ad61e5b0ac396ebabddf0b430f9787f7c3bbe1e9f0f33830fcc636166b0bbd8571c58020d0d265d58bbe77ea5cef3e77d800c3b655cef97c39fff4b50609cb0ae58772c2f961633049982ccc11660a8b04a5830ac181617f30f25826ac3e6609d92737979bcc6de53830fef8777c3d3e1e67061f965bac6df0a490bf19b1bc18ea15a50ed287d242c260a910b41831b416e9596f9bea92becaaae46030b358346c1ab631672921579be12463834b737d51f4f9754e6f852485f8c13b21ecf04d694e0cd8de15a50ed287d242c260a910b41830c42e720cc2b637c2004149217e5283787d442ea21f49063a85a04145217411f37541be10020c31170083244b14d5fafa18896ebc3cb60b5b0fd5825ac2f560b1b17cf56ebe193a66d119fd87b62e75f3c41252554ebe8ca21dd30f7e9ae82fb5f0d350b66576be157e7aaf3b57830ccfd5e45570abc9d334c1c26e0d042483124117e259f05e6832fafd5f1f7d0abc9838480f67dccbb57c7bf48aae59370abc9d932f55f15672d57c2fbc137e4ecf29ab9073ca15e15c52c9e922b4e47a613d0b3582aec180e15c734e792054971e69ad0fbc9e73aa15f5f2f0f7e87b14a68e764caf97dd73c3d8a593d3997974bc3dfa544d22ab878542af2452f35bb5ccbee49e1efd2a26878542af2452eae97c7bf4ec9a1e150abc914bc971e584ea297d17c4862264b719b78786c12360d1b0fd5831ac2cd61f6b0b7587c6c133615bb0f7d8351c3f8e177b307a9e13c18020c9d0ff1859b4163a09ed0f76877243ba21e930bb896fc46cea5ff50ba6835342c8215dd052c82682805f45f12188992dc96aa091b068d82c6c12da177139b48eaf418d6166b04b5826441722325f0fcd856ec3f8e0b5b23985d73e3dfa65ceaae7c59b481ed65cf8f6287de4ec9979cfb91e9113cc27969cf8f0d85c6c3f561d6b0b439fb3a839f1efd2f675fb3e2d8e60ccaf67c7b145e1a544ca767d253ccd9e588f160059b3e3d8a5ccf31675eb3ea31a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x988e1d0c7834fa7a25b9265d6f68618020c9d052087ba43bd20be904538255c3c1e0b0f05278353dfa821dd30f878204418220917063bb8f04191e597b301f932ec3efa166b06ad82363c343168f0547a528503431d9f57507fa862fa209790ee9bea854d42aea1fea087b7b9d431f7d2baf87b63ed43754338019fff4b506463f17c369a863ebe708d313f85a7bf543eaa13846875dcee7a169ef550ff5042fbe16670feb820fc2dde1777502087df413fa2f870ae79c77c3b960bf5059985d143ae62035216f98bbc3e5db4a18b4abf5043d3d94a18b9aa18853a420b9f46e0825e43ba61def0f5f820053e42088105f390e345f0e1f7d04fe8272c9f7a163304b3832cc3b661ff5256f67c863b3e15bf04ac98fecdcde0bf50b1b832bce0067ffd37c1880d4b5065dd75d90cbe1c139615cb0ee585f2c2c6609330599822cc1516094b060585fcc3c9609ab0f99827643dc6636ece90c774c2acee5217a90a37031a43785f1a187d48618020c9d0eca82e55a781e52184bc82da5524216950eeb823bc16be0cdf71e09ba7b5243e6210ecf9a17c3efa4fbd0f5f856fdc2432f8704e58772c2f9616330599822cc3b661d730f99858ddc7823f3104579b9bc17ea5a82f310c7dbc123e1f1f6910618861672fc210ed387dbc11de091f0f8fac884b5be097969106c887d3820976e910c231416d2685f2cdd8be1c69a20a8afe10c20041492a7c1064087ac4136215b106a48775c2d6e1db70680a67043ba6165756e082314d0be785f0fbe823f45f0e0c17318d8272c2b96097905b4859ac2c660933215f82a2c3de6170b0645878b4145a0ae304cc824dc166e36af056b87e948bada7c1860083275fb8216950eca82e5410ce0b5f066f9ba7c3ba683c171e0b4f06152e7c8d155a78f0612f21ff505b497e7b0783c9c105bb7f7063d7e99c10adf8559d9b8208f6d6e0c27f4ecbdcdc1fae0a3706ac7a6e6efae0c25e416d2c5c105fa87fd4fa7e0a3ee2e0c767df38185c18b3a9f4fbf3836e6f33a098e7cbf3d99c18f84ba706ec9a1f7d616072707fd821f9d052782d7c17fe0ce33b26bf5043efac2c10bef7fb0761821dbf0b4782e7c19c6764d0fbeb5b0595820bf538ef75b0610020a817ea085c3c9f7a631b0b358326c15760c070443a53042fedcac1d1609dcf4bcfa169f318d8573c2cea82c0d160f930585834fbd766060b062cd60c9b055d8301c110e94c0f660d8c6c2cd60c9b055d8301c110e15cf4a60d27bcd8bde4c18ab382565fa8216970feb825e43ba62f870ae78772c85be0b330eb9880d361831dbf4fa085a54161e571b2b9e8267c2d3e17f52e5e77d07fa821666cfa0c5a3d6e82f7412b9ebf5049535f741fea09ba7b6e83167505cf95cf4d14efd410fbe98c6c2cd60beb064d85e6c3eb61ddb055d8341c110e1e470ae38ae74a3ba402f0ae7af9050a81fd418b9ab79037a837c8d1e43775068b02675f0b3582b6c1ab60c6b0fac877ac19760b310adc82a534a832c013fa9b38030a830a950b92877242da2fe410598856443fb2573713da87b6362830ab1199e82ca4fcfde14185f2880d476ea398cc0a0c2d14f359fe41b6569dd7b7c830a6530c27790619c61dd30f7e82a3c743217e30fffb910414060a130f738579c2d6e09b7052782c7c16be08ff05ff8567418261eff4120827dc118a092d702092ecc12f21f96c120c7c2415d2b4410be89bc6c3b9a46512c0a945fcf59e6e5eda20c7e5c12f2080d2b3f79107f0821fff0b5f82afd4081f8418f8482314125ae04104cb825e4101a0b6904b08559c95ea2787382f781062fa2485ed020c7b7ca7be0bef5e00829e42cf2097905b285b95ef021dbf69c07de06193a1fe30b6e87b741a060b030f818779c2b6e095d0fae857dc10ae638f207f85f843b9a1ec534ae74e0618020c9d0ff1a8a043b2a0b950fca8299c2fae08ef05ae8337416ee79df0b9785b3c152e1dcd0b1687b142fc2628f3fce87e7ceafef2814340879b412da1e930b3287bb5cd02fe811cb7877242da2160910be7fa063e36089b064d87eac18d6166b0f0d877ecf61a5243056687c64d74de6818b85824cc3d564636c340c2c7413da8a810ee487c6c3f5616fb0fe185e3315030b9125437ca063d8e0bc70fd5875ac3c364d7ed140e0805a902b4817a40a32059902611b28bf85f84cb9dcc818f13bcc0319030b2779807d2061422f300da40c229de601d481860082ec42f621fb104c0876043cae0a17066b87d5cc836611b760087b143c36091b068d820b42c5a160d0fd5831ac2cd61737069b82eec2bf61ec70613856ec3df61fc7055d8b00576021fe51da187bb4ba2a7daedd80c7f8c152a16650f49879b4a66215d50fc67cc0618020c9d6a8082fa4194e175d056e831dc122e45570f6285f84105a162d1d7a9ec343b1e537f04c77540618020c9d5f0083444162217110b938249c134e16a70f6285f84166215eb0ef582fac3f560c6b0b358276c2d0e0adb06ad9bd737c0345570b16b2804999a6e5f047b73806142a091504198b0043d8e09c70ae3924dc3f560c6b0b358796c19b61f870aed829ac9c35ca018b0b8345c423a1ec5710096d5cec99e201943e829acd7ba6cdec100c7734e2fe0996de00c23dc3ace1e3766007b0063d8a17e136af730068efe1dbf0ab3b90043bae08ef31ff7900720021e0f068fa2004101a17f50f8b827bcc2361dcd29ff995431003d00122ab9eabccaa1d0018b5699103200363ff04ab87adc8ffe77ff060b939fc8aae17452b395dffe2fa2611b0ee69b3fa8fff080d27618305cb3be1dcd307f94ffea2fe55ceb1ffc2e7ca9fe322f0ee6858b495fe17d13fc789fd4a3fe7aaf170e831fc3d8a4b5f2ed7547fe18020c9d05a1877a417d2164f0bae82b74191e080f0f629180c2af2166b38b652bfe18020c9d0f62933fcd9fe0be90b2788782d9ff7aaf307f533fe2b2e09172d57553fe101a58ff0ee69c5fc76a158ff8b47826fc8aae5f7f2c9b974dac1ff50df207fc31fc2c5a638eafbfc26fc8aae577f0bf088472aeff) (ReplayFast.packedGroup 6 0x1fff6f28b074414f2167904bc85b95dda291d15ce885afbcba3179924c6697461802172505c89e6749b59b9d18f068249c3c2e0c970f138305c112e1f9740e8bb8442c2d91d18fff8587c3c1a1f16e0e8c77bdfda181d18574aab43fda38ed1178287834124ec650f768c7ffc2bfe1e0d062b63b463ffeead1062e8297417ce1fe70edb8327c2bfefad1ed68aeb4720a21df6ed68c2ba49176aad0f568c2a3d95a1aad18f62acb4395a31d670ab38767d69a1b2d1f0d08b0043d8e09c70ae382f1c3f560c6b0b35875ac3c361e5b052d829ac130e169b218b6d3463ffee7510b5b82c7c3dfee14106068774c167ec71129a3827dc15d21ec570d08b004e6ae6ddf0f638271c2b8e0bc7385487eac18d6166b0eb59155c3c361e5b052d829ac130e169b0fbe9f45bcea30801052487ffd7ca21eb104d887b5c196e0c0d0ee9997d5caa2165705b482314857e8351058a85b8cd0bd8351daa88b70419360a9b0b35825ac130e377d2b4d9fe7c2eadb551b42f87df58622e120f2a8c7c2415d21ec570d09a52c3d8e09c70ae38771c178e1fab0635859ac12d61d6b0f0d8796c14b60a6b04c385a6dc0a1be51f5288bc13bca31d6705f78bc14186609c56d28829e4c07a0a8f3a268767ccbeaea50e328c785c192e1e27060bba943b4a3ca6163308b703d4a30abf49286a946ad369961043a834549fb60ad522fa6494617de1edf0ba2af14415d2ac51047b6f14718a2ac51047b87b156cc1ac518f84a5a45c6218c518b8a8225458021ec704e38571c3b8e0bc70fd5831ac2cd6096b0eb58786c3cb60a5b05358261c2d36e0514828c7c259f21e051ab4d95af4917e16d90f6c9fe7ceeae0a76cfc8e3e443e121edf67c8e5a4526218f91cbc882c5415d2f3110bbb65e478722d3110b6f85ddc877a46030b358356c130e287d0671a81043d8a899151c88225458025d1b675068e46ac8efea0e1c8c256419c6a191502085ddc3d8a1f7d17c38272c3b9617cb0b1982ccc11661db30eb987ccd13221ff5101a904f42b42bb211386b0c443e5d89918b4bbf9842fc21f793d1f894d4c585a191d748834542e2ae6615f48f3a44d0beea610fbeae5835d23cb117b4873a463d8a0923067b7da46ac8e7cbadb48c2a5c2dd26a5acb48ce8658122c891564882fbcf0bec2910f8a8b70419360a9b0b35825ac14d609872b5e95a6c6efa7f9f068b70a47f9223a4d46e07f246ad7a0a6b0b358571c5802de60d648c59141a2a0b1505f7a95843f2ed4110ad095af42f560a6b0fd5859ac117617070ae3958f5a7c1c8918ff182eb42f5a0b970b7487835e5c2de11068e7024616d28f11047fa7c443feaf6a0cf88c24fc181a7d3f3e1fa87831e231dd305f7bec458e220b3f0606960fb4e230b15798871c463fea99111cc67ec47c782f6a105faaac44162ad310d588fcc45a621cb119600b3984a8f9f3118f8a972edfdc1d311b9c1828fb262308c57188c2e7d462315bf7e8870c4794c26bdd318d7f4462fc60bef5808af8442c061e03047f856bc2af2f0110fcb825e416d21dd3688898fec167e1ff50661a64461856092b0b19822cc146609730fd99667ba2230b1516e0b84461936166b05358261cad36431adf08c2afddc21de118b838f6bcad35ee11c2088774de4220b150f8a8b7043e360c9b0fd5859ac3cb60a6b04c3a684481ce433ccd08d0cf4ad360c0d318db8f04115df211de0898fecd0bee3c15e70822bc14de15790662b37037823540d6a089e17d94c20b1716009a17c2b8e1f7d298d75046198a1dd33b2fa958579c21716c208c29e412f2981152b08265b30230b150b748b7051a4273df068b7c0462dd2a560d808c56841022a010c808dab4c2ce2278cd008eff84112a0d153d9bbd9837fc356bd0bd5829ac3f56166b045d85c1c193615c769f082fd4181a54410f5f932fc157e2c016530833143ba6b3e10f4b829bd79c271a6d9f0f8f04132dd3e1ff70a87844c8a339315f090ef458025cdb225dba984198af9e104bc857943bca1f970b8b8765c2b2e49b514d68a9345f0df9e1e4f087e5c2afe087f059f82da51cc1c9e18ee9926d4d00e2f875e709ab4c2ae21e6ed0f0c7f8c175a17ad311f7fb86192a4cc2df70e1b842f56086b24f787eac18d617150ffd85c1c120e1f1d044e82fb575c208ecc370ccdf442229960dd70c32742f56156b0fd5875ac10f61587375e7cb8610221e0d0fbc988fc2e0e08870fd5859ac2f569960de70c5b8c10020a4917c38272c3b9617cb0b1982ccc116608730fb9875cc13561f331bf8b838417e215f10b4087d253ec217e30ab28269477661d930b097838614920a894fb087a946c85ff6192238577ce7061e3ecfb0c29242fc62f8704e58572c3b961633049982ccc10e60a8b0b85875cc135617e51f80858942c2638470fa472d863fe20a631bb07cd86180e0d0704438571c19620ab11600ab58411920b2910d39f77b3ac372fb14168a91b5ac31dc90432821a4ab7e0a94dab0d8c6c2cd60beb064dac5034ac31e0d0fbc82044ba7ea960dcb0c59ac14d699618600a45841939a961860083274102233810b35829ad22c30d5b053d8261c9b35c1618ff8855c4ed75fe61841bab9842d2dde619d26b29833cc30ae90b748585b5cc31f79653073986f7be15c6c730c7fd514c1f661eb30ad986ac8eca60eb30cb704f7be0c9af330c304411eda661860887bdb8cc3169b3706875ac178e4bbced30c7ffdfa820bdef530d330cc1e9aa618ae2914f394c30ce34930629863f9a43533dad9a2fba4c309d91e1e64987c34215a15ed0877bc3ba60a8f0adf87afd98c281a0f630c20041102df40e630c5cd5a8c20979381fa4e83a8c30c01064ea81842d2a1d9505ca8219c3baec861381fb8f0418220b76e430c567c181a4c3f265d87df42cd60a7b0ada68187874215670400829252f420c810f58826c4182e503f3e5d82314a01a7cbf289b65e874f424afb3e5d69e8727421ff50ecf9469c5f0e09cb0ee585f2c2c660b330459876cc3ae61f333b1d64e86ac7a7cbaf1d0c28b4efc6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27430fbea8e243fbe1e0d19638cdf42bd61deb0fd5831ac3e3609db056dbce24142a091505dc85d642c71f389d2c48a71c3f7217251e408d24347130b430b9a9ec6c18060c2d0619875fd4b12ae8948c487eac658e1f1d14e387c6c13da553cd2c4c7f9414ca751b7d4487eac2bd60cdb52e8858e43b921759044d8d85c18d615dac8c4eba243f561f1b04ed87ee417721e310b6885d64aa7add40d744c30042bd60cdb045d82a554d121e3972e887d634d130c01050c87f649b59fa898f8d8276c3b92361705c885d65ba81ca898fffa0a2419ce08b70b2f87dfdc51316ff5144f2245fa821ddec144c7ffd1912095f0bcba7227fa821fff4d588204417bd8c898600a922418820a174a44ff5050d620836d244c759c18020c9d4444ae2263b2a0b950577ba22615beb6910b9aad2831113fd41484487bbda1130ce35044642278562dab1498868226187e1f2f0f6785a5c2dd2a541493067c262d1eaf08f784c56fd5e131d670547858dc2ace1dd3458475c27ce120a8f658479c2610021fff0f808219c15ce09e77ea0af425d8c2a309059372c262c6e8b098ecfbf504137e1edf0f1baf4250611a30984d687f8585618309c038ac1c45e09bd098f8482314157e1ebf05478bc1412b215670edfa76c43b9aaaf10ee582ccc3ae637f14084ad824192a0b150f8a85ba43c3a0a1d040e8225d2d620a9773589ef7d95e181098ee6af6c555e2713f04e585f2c79a616330459b59c4488db609f2f882e7d24a21dcd5ed8aabc43efa08fd5e708272c2b961dcb05e585f2c2c660933059985ccc11660873048582a2c3de60c0b0eb985fcc13561e0b0f998dfc5a8124ddd53f8a9023a8130cc50637832b575e1a409ebf8a57c418deddf139df856856fe28ff10f9798c6c17321fa50b3585b642b8e1e5b160087eac152a0bdb061d8289419f2218730d687bc4ce0d8ff18bf18288da4c1b7f1a4ef82003afe396b140a08568573e1a7f18562b2fc52d620cad0f96ae7c42b2e1d970ad0a404397e395f10637b77c42b4283f10b35829ac1ab6098736eb60fc62b8e2c01213f87b3bbbe30801356987a25c74215df1e69859c412e23bb52bda657c61022b9f0f2f8c2bbc3ddef2b142f8c32b412461feedcf8fdbc43b3ebdb155788272c3b9617cb0b1982ccc11661db30439875cc3e6637f14778832b43e5a339d71e09c4fcee7eff60c778c7ffda2e1f6f1ed78af6c43efa2f05065687cb43c1abce17438aebc612461e6eed78c7ffc3cbe092319236abc65f0ebdb0e578c7f8c3ffe16697a788224c2fce0bb7044f8237c3bfe0bf7615885ba4195a1dcd052b859fd87a2bdb0fa78c7ffda1e208e70f9b8287c14be1f7f0b7bba9442dd20cad0f968774c118a0b970bdf879fce27e403ee878c7ffd85621dcd6bb887714174e1ed706778787c2aee16e90656823157b620897389f87fbbaee30801052487ffde6e20c810f58826c416920cb73d7a8595c2dd20c1705a290afbe6e30a490bf187ffdaae20bc50be28769c3ede161f04bb85ba4195a1f2d0f8b85fbc103e0b453a5f8e6b3aae31fff533882b9c3cbe1ef70ee9a45c42ade09455ed8b79c53ec217970b529b46dc22209aee8b8f79c42f2d91718fff9977c2cd60c9b368d85e5c118ade71ded89c4fc5f0e6b3704e585f2c2c6608b36b38c76cc10e61f333b9f699c610022dc10b74b4444195a1f2d0f8d8326c15361fab0b35825ac3cb6098732ef8ddf4ad367f9f0b6c87c6588e20b456638822043ba68470e638c774c1002b87104ca85654165e085f43d887ebb88e30b275838611c6168a0aa75c38ef6c579c25bb50b8b7a1c6cbbe73bf0b3582fac1936f360d838c23dc135a0b9f6bd8b0ac414bec7b0c038dcb0dbb62a7b15bd8abec59f6283b0d7d8c30443aedcfb185cfba94412465b36dbd8c30442bedd7b18ae485c9c135ac2b0d3d8c304417edc7b18b7fb8ec30f6316a50ff89617c3e9608cb0b19822cc10e60a8b0f8582a242fca16f965b078ec63ffe08b77d5887dfb07631fff53307f6c61822c2b0ded8c2315db61ddb186088795b3b630b9f75287b6c63ba6fd413c398bc155d420c9d0ff1bdac413ba1dc30be18324db3623f313b8b766c614ae08110b74878343ef2c2b10f96832b42efe167f385fb05842ede0cc5234d82ebcf2660a3b0b1d831ac2cd6086b71587dac6173e92510656902032d63fd410b4b79ac61936088716e085c730d63081161587eac62dee09ad752876ac610220a56cd58c7ffc13fe1dff0fbfa0ac417bdf2b18fff8787c2e3e0a9f6de878ac617d60c9b189e70ac63b7e82b1fee8877bc3ffec8b1062e8297417ce1fe70edb85edc193e15ff6c58a7f442cd615c71600beb4554c2bad0ec58c29e412f2981135cd8315b91631ebf0ee987ffd57a2c8310b3c825e42dca97310b7382adc3c3e17970fe7826bd3fa2166b05f58326cda36691b272065cc61802ca316298834441622171104e48269c2d4e09270f989d8dc2dd215eb0ef582fac2fd61fab0635859ac12d609db0b438291c15b60a7b21128321cad361fb5043a820542c2a9931501887c738a63ce316c9885ba4142e9810ec98c78dd62619931864e82ee416b21f990b1c834f42bb9b131f098a84c4d7361e16f098dae6c192da131b5cd8789c182e0d17058b9b9bcec6e1ec57188afa439c631fe304eb8332415920d130b898225c1a5e0ccf4fe885ba42cd6bee105f595a6cf406337ce518c59d5a46217a704eb9f4fba463bc310b748789c192e1e1704938285d0821bc31f618a170412465e32f618c30041a220b110b888269c2d4e0927140f857ac3bd60beb0fd5831ac2cd609db0b4382b6c1ab6781ae418c759c2ace2f050f1bb6f454e220a8f6fe8680c6193a1fe305a18334c12fa0942efe8c767ddfa19fd18535b4f43dfa308010524a7e443d6209b13a3eb29842c8aa5616328afa443d8a0b69211b90afbb7a31ed70b07833bdd4a1abd1853c82de4154e65f50bfbb8f43a7a30a7b04c3aa943c7a30acf0faba0f4387a308c5389f60f462d4ebe50fee8c2fd43c6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa490fffb02a4190216b105a48349c12ae1ed70eeb87cdc196e1eb705dbbbc2414f2167904bc8235c2eae0c177ea085ba43fae86b10f06832b43e5ae128e054c77bd3f921dcd0b478759c3c6e1fff73948297c3efefd410eef832b4124617bef394c7ffd26520aef04af85d7c15beef09053c825e4152e16e95a5085cd4102209235ea064ca62fc609bf04e18bc143b3eed297ea08599c195a7ab4f694e34a5fa8285f10f77634a7bf92fd417784829e42cf21e7904bc857943bca0b650b7287b7c195a1f2d7f14a798417ee1677053b8585c3c1ae129840895634acbe569b49147f8a6673a16e90f0682044d882289d631494d04ab1a32c71e639597c5802569b5ab0718a62e2a0cc5521487df45f0e15cb049987bcc2e16d4292ac69597cbd5292298600832753052691b050c85865c56252330b20857742cd61e350edd829ec17aa0bb4ea14c78bc2d5ebfc9327e690a669761fe92f5494d04acbe569b4c14c3004193a691b7158859ac1ab61fbb053d833643f3217990aee8590415aa3e46dfe4c298d3ac1dfc984d6aba833f93ccc904df87ffdf7920ce7045b85e3c14be165f0fbf85bfdde12097951447ef262d1e1e370fffbf7242bfe1e5f04afa0f243deef1490bcbb71243ffe9ab10ff082f7b07931f0949a47f727cb92edc9064b825e5de11edc9f784825e418ae0a974ae4bf505fb621696cae4f13242c2de5c9860085f442dd289c904208319c3fcec9c97ea0a8c243ccdc9c9e26485c9b13930c01064e825643ef2b8890400b4d25f5921e9504ca833bc3ebe08df0f0087a742d3eef090b3c877942dca0b2f0567b9d243d8aa7490ebb7eb27b592fd410f7776b27b99216450b8a820542c2a1ec504e2bf325de1216797664b55242eee1efd6a807f3263d86d54905fb77327de12167956647b327fa82083ed664ff505a111ccc984538219c11ce09e77784825e43c4ed34976307132610021fff49a485a543d2a0995063382f5c161e0cef052f8797c3abe08df0f0087a755e120a790b3c879e412f21de50b7282cbc159e0c970b74b4d242d3ea74973a4e950594c1a7498b8a87bf4125a43df040c82bcc1266084b34ef832d42fea15a12b8d8267ba6931735435864d261802cc490b2283454162a1715040a858542d1ed549062087b242b6e948978a48285baa931d6758a4b1525e2920856e2a4f25257292f149052b6e5275e120979054ba5ac5fa82d148e4a4c7ffc2f2ef14984bcabc23629317d170a474527de1216795188785263ffebe490b2f87dfc19fee288df24c3004193a1fff6b2487654172a0aef04af85d7dd111d649ce4482fbc193a1fe34e248340c16061f030ee9bf5043fbe08110f0689a048a7e166b0535b09243b5e16796b847092618021fb905688fc742c81dc498b9ab69833893fd414358830fcacb5cc49cf84829e42cf209790b47832743fc61fff654485b7414060d03058187c0c152616930ef3856dc12ba1f5d04ff8215c3b5e0c2f3ad685ba42cd60a6b06ad85e1cb1be) (ReplayFast.packedGroup 0 0x2a3c1002))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b58 : f 58 = true) (b60 : f 60 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 78, 90, 99, 113, 117, 121, 155, 169, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 117 ||| 2 ^ 121 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h117 : (2 ^ 117 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h53, h65, h78, h90, h99, h113, h117, h121, h155, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 117/2=58 by decide, show 117%2=1 by decide] at ek; simp [b58] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b58 : CertH5.Sinz.extAssign p w 58 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (58 : Nat) = CertH5.slot 57 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (57, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 57 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b45 b49 b56 b58 b60 b77 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1838083a181d040e000e87fb60fec17ed03f686fb02fb407db877b037b40bda19ec09ed00f6c3dd81dda06ed0d76057680bb7873b033b409da18ec08ed0076c3ed81eda076d0db607fe82db701b60eb6835b40ad832da096d805b079b41cda066c1a6d0536f809b071b418da046c186d0436c00d83f5a0fad03d60dd680eb70ed606d6816b43358135a01ad87ab03ab40d5a1aac0aad0156f0e560656812b43158115a00ad87cb03cb40e5a1b2c0b2d0196e1d2c0d2d0296864b024b4025b0f160716818b43458145bf01160e16830b408582ffa182d820b000b40ffa1fcc0fcd0be6e07cc1bcd05e680f3077341b9b0dfe02e6867341398039a1ecde0ecc06cd0d6682b300b34399b06660266863341198019a1f4dc1e980e9a1b4d05a601a6875360d4c054d0ca6825300537c3c981c9a064d0d260526809361c4c0c4d022686130213417fb801307e340f1a1b8c0b8d01c6c3b181b1a058d0cc604c68063787a303a340d1a1a8c0a8d0146c391807fa0c8d02460c468223700460f8683c340e18361a0b0d80c3074341a1a050c190dfc1218021a1e0d07060306868360a0c020d0e06830301034301b8203000343fea0ff417f503fac37e817ea03f50efa06fa817d7867d027d403ea1ef40ef5037ac35e815ea02f50e7a067a813d70c7a0efe823d401e83eea0f7581dd06dd416ea03740dfdf0eba06ba815d432e812ea0175879d039d40cea1a740a75013ae1c740c75023a861d021d400eb0fda07da81ed43768176a03b5e1db40db502da866d026d4036b0f5a075a81ad43568156a02b5c39680bfa0cb5025a0c5a822d600b41f35079a81cd06cd7e0b340335069a814d064d4126b009a0f1a838d40c68346a0a35c0468386a0c35021a0cfe860d6083400350fea83f505f540fabc37a817aa03d50eea06ea8175619d409d500ea87b503b540dab86b502b5405aa1cd40cd5026ac31a813fa08d5006a0faaf83d501d5436aa0b5403550eaac1aa80aaa195504aa00aa87957072a032a8695414a804aa1c5583150115430aa085400550fcaf07ca03ca86e541728072a1d95836501654332a099401950f4ae0e9401fd034a86a502a54052b0e4a064a812543128112bfc01283e2a0f15038a0d8a82c5603141d15068a814506454122b8045078541c2a1efc06150d0ac1428042a1c15060a020a860578205000543fca0fe417e503f2c1df837ca0be501f20ef28379702f20cf28279403c80dfa1ee583b901b9435ca0ae402e50e72f83390139431ca08e400e50fb2c1ec80eca1b6505b201b286bf70eb206b28159432c812ca01658799039940cca1a640a650132f0e3206328119430c810ca006587e903e940f4a1ba40ba501d2e1da40da5057e816900bf439fb0cd200d287a941d480d4bf0d52055280a943948194a04a5862902294014a1f240f25067ee04fc18fd047e81c906c9401fb0fbe059280c943a481a4a0525e0f7c1925049281df004943c4b071203128689436f816fa0a25c06f8044a1c250612021286096082400250fe281f106f17c1788078a1dc506e202e28671609c401c50f6283b1075f40d8b86b102b14058a1cc40cc50262c1188018a1f4503a20da282d1780d1035f40afa1d440d450cbec0a88328a01450f220722819170d22052280914388812fa0c4581110611402fa08441f85fc1f080f0a1b850f3e05c2839f603841d8506c2816106614130b806107a141d0a06841a850542c0508390a0c8502420c4282217802107c141e0a07041b05033ec160834fa0a7d013e01828741706820282864141208020a1e058381071f418fa0604047df0e020602810143008100a000587fe03fe42ff207f81bf905fce03f81df90c3e821f037e400fb0fde02fc867e413f003f21ef9e0ef80fbd037c81ef06ef4177b01de017c873e419f009f218f9c11f001f21f7907bc0ede836f607781b7905bc80de075e7e0d7805790cbc825e005e43cf3073c02de866f40cf034f20a79c04f038f20c79023c01dc876e60db805b904de806f07af41373c03703d720eb9035c0d5c82ae60ebc06bd0d5e82af00af4397b80ae072e4197204b80cbd0c5cc117001721f39079c039cf86ce02ce43a720d3805390c9cc127002721e39071c031c868e7051c011c870e4187008721839820e000e43fb20fd817d9025ef03ec0dec82f6407b03bb20dd981760676413b201d81ed9076ce06d81ad9056c80b60736419b3026c0c6c8236401b03eb3fe0f5807590dac82d600d643ab306ac02ac8656412b002b21e59c1cb00cb218bd045e005e809660c5804590c2c8216001643f33c1f300f321b9905cc01cc876660d9805990ccc8266006643d3383a601a6435320a9802990e4cc19303e7a04990c4c044c80267c3e301e3207190d8c058c80c660f3c1d19068c8146064640e7b8246004643c320e1806190d0cc1430367a02190e0c059e83067810600cf43032081800190ff4c1fd02fd207e90df405f4874f7069e01f4814f432783bd2093d817a067a413d201e81ee9f83ba01ba435d20ae802e90e74c19d009d218e90474007487da707b403b486da416d006d21d69835a015a432d2096801690f34f07340334869a414d004d21c69804f031a43c7a0e3c063d0234e1a3c0a3d0c34821a001a43f5307d403d486ea417500753e1da80da9011e870f030f40b53021e0c1e826a403503d520ea9c0d5035520aa901540e54832a604a8083d0c54822a002a43e53c1e500e521b2905940194874a60d2805290c94824a000f40253878a038a40c521a281fdd07eec145004521c2906140214fe18280829001487f203f242f9303e40de482f2407902fba07ddc3b901b9205c90ce404e4807261ec80ec9036486f702f7407bbc3590159202c90e6406648132618c808c9006487d203d240e9386d202d2406921d481ddd06eec0bb833ba09dd02a40ca4f8252005243c9201dc0e490324c3490149202490e240624811270c240424801243f101f12078986e202e2407121d880d8902c4f0cc404c4806243d101d12068986a202a2405121c880c890244e1edc18890444802207c241e1303840d8482c2406103a13f0684028486424121002121e0983820182434120a0802090e04e0c0804090c048202000241dbb0ff807f885fc40fe00dba1bf1e0bf01add056e80fc077c41be302f80cf8827c403e03de202ddc1de00de21af105780178873c60cf004f10c78823c003c7c3ee01ee207710db805b880dc61d700d7102b8865c025c43ce387370337409ba18dc0a710138c38e018e204710c38046e821c7801c003743eba0f5c075d0fd8c36b816ba03b101ae0eae876c706d802d8866c4136003621eb183ac035740d621ab00ab1fe02b01cb10658812c062c4116300580f9883cc40ab832ba0731c3660166203310e980698814c6193009310098878c038c40c63c3460146202310e180618810c618300831001887f403f442fa381f406f4417a203d01dd104aec02b83cba0dd102e80ce8f8274007443da20ed006d10d68c15a005a21cd102680c6882347072e032e8697414b801a2025d871707d441ea207501b5105a8f062e01a8875441aa00aa2195181170617410ba005c09510fcee01501e51072883e701e7414a301280e288314408a030a3f04280dce801443f201f22079186e402e4407221d900d9102c8e1990099100c882e707a441d2303480d4882a4407383b3a0d9de02901c910648812406244112300480f8883c440e203622059dc16200622199d0688028886446091001110f08838401847c3420142202110e080608826760410181100ce87a702044002387f803f842fc20e9c07e10df0c17c007c21de106f002f0867878278007840d3a1a9c0a9d014ec39383dc20ee1064e037086b87057001708738419c009c2049d862702274013a18e008e1fc01c03ec20f6103b00db082d8603601f1d0eb083580158432c38258005843cc20f1c071d0730c0cc034c20a6101300e3083187811806c7430c2086000610fd0c1f400f421ba105d001d08768706d002d086684134003421ea183a801a8435420aa002a1f058e018e872841940094218a18228002843e420f2007210e8ee1b200b2101908748034840a430c900490804843c401c420621e1a200a21011087080308408430c100410800843f801f8207c1c378017820d1d01e00ee08370605c019c104e0807007b07e0ec006c10d6082b000b0439830660026086304118001821f41c1e800e82051d0c8e0da0824760b4003410ea0835001504023bc32803c3a094100a00f208390606401a4105208090071041883811006104108200401f8107c0c0f0037020b8101c00ec0f8360016043302098001810f40c1d000d020e1d0d40030e82a070d0e0140872041900090218818220002043e020f0007010d80f05800180874041a000a0219018240004043c020e000a1d0300e1a000a0101008700030040803010e0c008707410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15371ac485e4c3bd617eb0ff58206c2ee61cf3057987bcc16e6148b041585dac3b960aeb04958222c47e238090e248292469923b490a914d326100208c90ad1825f415ea0b21053a8bd263d020bf10a3885f227693080104648714c2d660b950f9485f242be21e810e608a12262930b93045987d4a7c931f530f798786a6c9308c90a45820ac701217c90b3482fc4172a1dcb0e79878ac5411284984648714c2916082b0bb585f242a460bf10459829d417260af511b887faa6b130abd12f8821aa7313200914f88d7c46d1121898af28248c4d112e898fa88a9826d131e171e4449a262ef225f104a54aa2610a21e5b0e5848a263f2215289e44c5edc5913080104648e02447e21c4905248e7c42ee6082b04358306c157a179305f585fac3fd608f30e7982bcc2a361dcb04958ffc42f922e0985f8857c43d021cc11504c29d415e932098400851c414e21e810e9a82c8415e938098464857a43dd217c89004c97c429153ff184648714c3e5208a905ca857945f221f5291f8c20043f421e610f404d7c616e625f18bb98e7c63bd6179294f8c222c3de6081b0bc94fbc639e61c6a9778c7d5478e223b10bcc8766429c932f18bb9873cc10d60c1b05758cd8249e308ad053a4e3c6287a0afd14b84c3c6100215a10a3087a025ee30be905268558438921ef519b8c7c2c46e30af304954f5c611da2d718f7a8d5c61256257185798e5c63fd6179294b8c7bf42e6531718b20872843df13e718b9c87be42b721eb89338c716428b214e49538c7bcc121532718be18516438f13c718a1e82ae42e0617389238c29342ac23d311e1887bd240e3080505028795c3bb2173893d8c2014140a1e5695d8c73cc2fd533b185268d2c247630a530f4e874cc3f1935b1843582af24b633f410b9c4e6c6287a2ab10b3e877642e721cb90ecc8540c3d7209f89558c50f42d6a08590ec685df4157134b1945088684674228b186058242c2ee61ef304358306c3dd633609d98c5dcc10d52b3193a885faa66630813055e48cc62c1a158c9e98c2fa42ac20a4d0b18494c612e20bcc9c98c77dc1426090e9898c23bc142616be9f18cb0c42e152e318e7687584172632310a9c4a8c615e60a4a9918c292c15e61fea9e18c78ac58631cf30b054d0c640620bea9218c293429ad38318bb9877aa50631deb1818c5dcc39952031847982aaa7fa30a830a5c4bf463f8617329be8c756c6f221e9b0f4e8cf462d8e083c91e8c2a6c2fb6152896e8c2a6c3db535d18a1e8740c2a061fb294e8c294c3bb6083b0f8d8566c13f614c70bd387d54107a1fdd0f4e8b24259a316f51a68c2bac39e61e2a9c68c5dcc39e6086b05758fd46157a09c30fd14dd462a7216d893a8c73cc15d53b519a60854a256a31c5f0428828ba46a30a530bed877ec158e1da71588854a43fba1ce90aae87d54166617d29328c22bc10a208be9528c5e443f221e2e9128ca64439621e5b0ead87c6c3d361ddb0b6389c4240a30a9b0efd87d525f231ec30b194de4614a61e5b0ead87c6c3d361ddb04d385b1c2a5217d30aae87f7253230c010b908af8243230a9b0aad4fa46142a17d29748c3004287a16d504ea8717c133a083d12f085632592317b30be94d24614a6155d0e7485f4c3eaa09a71f88c7c6c13f52f11854d82b1a6e23155d0be949c462a5214e90fee4ac46158e1da71188cf80410793d118a1e8771c154e167d1c88c7e4c3a0614529888c5534127d21118600850f4163214e70b1b82e3c2e9e1ef705828204442821739054d82aea70230801046487a042f92152104f4858c26fc30ae50f1282b1277c314e115f0c57842c8133e18bea87c3247c308010464824442a220c3092f0c8984390d39e18e35873cc2c3531e185298776c2c7609a711b04db863e3614c69370c3004298e25c10f8d82b8417c22c609670c714c16e620e110d04e38638a6148b1450883862ee60b430ba18ce026ec3143d0bbe873f428a52b618af2875e266c32bc11a3048d862a5217d316b0c2c246ac316150574495861002340104644a58639e614f298b0c200417423cc09f30c770c3f452e618a4d85eea6cc308010a408565c68c12a618b5c85de264c31e59049c4898629361cc69e30c7c6c58c3171b0b204d18638a620610ba18ee844f821f529030c714c3b4617a305a189e8638e61f529dd0c714c2e86392099d0c200411922ca10f4082d44174216311710877a42f9121a18e2982dcc29e616f30bb9873cc3de614eb0b0d859ac46412ca18464829844c422e210be44a28638a6148b054585a2c2ee61cf30f79853ac38d61e1b1190caf043ea61c7313e085e8c72431e23055e4a48610320a190a9448486119220210e294b88613d217510b18498863bd21c910f184a88615b61edb0f8d82a6c134e0ac71210cf8043fb938218a1e8790c3886167c9010c2d4c2f913fc184648714c3b921f5293e0c71cc3d861fa295e0c51cc124617a291e0c5d243e921f091ae0c53c42c8125c18a1e8531c158e1f1b054d85c6c138e1edb055d859f43e921c431fa0872e279830a610f404b3062ee616aa9a60c7c6c3bb524c18f40859ac3de616f29860c5dcc3bd60b929fa0c3004287a1fd90b81859042b820ab899a0c270c1619234184d4820f27a830a430e5c4b5063e360a9b0b8d87b6c2c821f090ba4485063b4e3e011c204b90618021edb055d889043e9215c10b9c4890618021c9b0f6d859042e1217489c20c556c2fb60ac71020c72c429622f818fee820f429d21da90a944ae063e36171a99c0c53ac3b452381859287e0c2a712d818f32858941729258186008726c3db617490fa485c245d0308f10b204da06297616bb0f8d87a6c3bb609db0a94874242e9134818402855e2490315e5049187de2510315290a688590241030ae50a8a85c1413093701852985f6c14761dfb0ed38f8043eaa0c15050a854a42fa617910bb8856742f513e0192008294a5c030b310a7c821e24c030c010e4d879ec3af616410442823c438893401940087a0248031e730ab985f4a500314f30e7982a2c2f91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94b1bac82de27a6b1e210f404b4d6686a3d449a9ac2004119220090be4857c473e2177305b98a6943d01263584648522c1296086b0be48ee8413ca30289a1ac200438a617010f808e754168617430aa98568c29d60aeb0bb9873cc13d6170b0bf58712440720b929ceac2004157a29f10435851ac389217730479874843fe217f10f10877ac2a9615eb12408ff6271ab1c530bc9877ac17d6177304798306c2a3616330fa94ad562c9e2e5499aac77b4166a36a49eaac25ec2af61f1b0a4d8776c134e15fb14908d5627cab17330be94b95610022a550e4082a5c6b112a55852f8f51264ab1d0b112ac71c414913c5584008b3843d0134558e1e828f42c7a1e3d049e8a1e453e235f10e248292413e22ce516ca8bd14478a3a9496cacd1942f261deb05f585fac2ee608f30e798306c2a361dcb1ff84ea56100208c90fff87a045e8a2ea50488854443a220b110ab38239c3bce1f170a4b85a5c3b2e1ec9060b82f443c3221890e2987ffc2f261deb05f585fac2ee608f30e798542c105608ab0b5585eac10d60c1b0b958772c3e560aeb1a3087d4c3d861c750b2685974291a151d0e8e828cc3e9a151705ca852143bda1ce505728ac44121209e7054d852b43e4a1e7b0fbd8778c3e0a1fc49672c200411921c530fff825f45b7217930ef582fac2fd617730479873cc18360bab0a8d8582c3b961f2b05758ffc42b4609230fa98d1943d0209110a88820c458ca164d041a8e5e258cb090d18bc4d19610021d010af88e51250cb0a9b0bed8a48240cb149b0ecd4fe962e361c9b0f8d82a6c298e1da712104ce9645521f5291d2c714c3ea61613050d823cc2bd539a5852182032534b1793040d87bcc111626249752c8094414936a59e528a48456220a9b0ac387e1c61493ca58eed85f6c3e360a9b05c38561c614b1ccd0f1648296764a14d69f92c5e4c16fa0beb0479879aa764b080104648714c17d23a250ad287694172a15cb0ee585dcc39e60b730b8587a044c4b167105244e896100208c914f88d7c438920a490f4085d0428e2394505348af12404b08010464824442a221e6705f48af1610623a690b0548f16109a24c512e28e6e43ccd25c5946282f7c3c9a0801048f824fc29ae20091af88e02413861e810fd182a443dd62a710f1849316518a1d4d05ef4a3163ffe09be9862c7ffc182e1d4d0a4b4bd161192264515a282f244c092b4595228c5146a8a3d4584008d7c43d0135458a388247c728b08c914a2c80242f913145846482724401235f114f88b2224c8b144d04e18da12548b08011d4287a04488a1ee914f882922488b08c90e2985e4c3bd61feb040d85dcc15e61ef304058212c1296082b04958222c3dea0a490a2482934292a15e9144285e946c9136858f7a8d3443f453a8585b987dcc2ee608f30e85828ac3bd60c2b107c85122510b081b138287bcc162a088b05244dc1611e6172a9382c7fac10360af30f798292c1256088b057a851243ea20a751a408df64101216d90b4c8b8c24c0b080104648714c3ffe35f110048a7c4591215110e88874043992218917bc82924289214951e7c87d4c2f261ec30ef582fac3fd61773047982bcc10560aab05d58546c12561633057a87c7414ea1f2d0ee64f3e618360a1b0bb9823cc14561deb0615883e615ea24f105c94bde64be21c53060d87d4c2f261ec305f5823cc1756151b04b88e5e63ffe1f1d18bcc79942c6521798e298248c774239e10fa9499e61296086b1dd085de264f317730a75489e63bd6081b0bb987bcc2916088b13dc4a1e6100208c90b5887ac472312fb990048a7c44f73380905244eee610021cc10460829247c621e3096dcc25f46b73179312dccacc43f4539b98400823242a221d1105e488f8443120c0b048585dcc3de6086b060d87bac6cc134b984008232448e21ef50a88858ac3c56092b0479873cc15e61ff30b0587c2c3c620a490b9485d041321393985c98240c3bd617730ab54f8e618022b11054d8726c2c820b910e588796c3ab61f1b0f4d8269c2d8e2310941cc2a6c3f0d30398e4d85902407317f117ec4ff662c260b9297ecc7fc42c2537d984008284c115a1c490a2482c54298237511a404d76610021fb5059082af4389221d984358fb662ee61d0a976cc96c42cf936d98490875e24db3080b04a5821ac157a3ba10bbc875e411b21f50926cc5e4c2d721deb0bb98592a41b315290faa8fc443bb537598b2585ae24eb31fff055582eac293a09cc91acc583413193d598ef885f225ab30a9b0e4d4d5667c021f5492acc593c100208c917948e664110215110e8885b9c2b2e16011cc48788c387a2c598bc9877ac2ee6094b05bc825643bd60beb0bb9823cc12961d4b0fc58232c2ef20915057285c14133215849cccc2004119223190fd08dc64405235f111f885ac43d6216c90a9b8a7c43c460849058a85e4c3bd6177304058592c12962e889b8cc23dc2f2623f10ef58cc662ee60b72918ccf864100208c9148c85ac4723329f10a244a466401229f1108cce02438913e198400823243d623ae910148d5a4387a25f105b98522c18361d1b1c04889a453e20a490bc98232438a60beb0bf587fac11e61cf3057987f2c3b96092b190485f242cd21e6905ca830cc6dd31f5305f187aca75d308010b1e874f42f261deb05f587fac10361773047982bcc3de60b730a45820ac3f96092b04458e024149232091704884826ad320290e1e896a42ee60b730a458e02444d236698ad1899a615d63a698e7985fac2f2532698b3482e5244d3080104648200c3ffa0b9305f587fac103608f3057987bcc3f96092b044582bd414921cc119048b6a63d0215f10be4496a629d61deb0ad18c6a63ffa0b9290d4c714c795215a30ffe8588c17261f530ef588aa62ee60c1a9e54c714c29d60aeb0bb9873cc183617eb0fa982f8c17252f2984648714c168617430fa182a5c3aee0a3d05378568c29d61ceb057585dcc11e61cf305b98522c12961fcb0b85878ac47e238090e2482924641217c90b348c0a614d217789014ce6242dce) (ReplayFast.packedGroup 6 0x1e5b0f8d85c6c2c7616410a8482ba25207160d05c64c40e2bc63d109081c7d5c16da0ad69701c23b46e59360391a882a6c3db61749047487da43fba1f551a01c7b1c2b3617fa9c01cf1c415722afd0a3c4800e17f61e9b0ead4bff63ed21f549bfec294c2b761fbb0efd82b1c3b4e09b90a3c87d5439d216150bee854cc2fa521fd854685f027dfb16c31c6a4bbf6142616ac9b7ec50f4181a32fd157ec5df42cf932fd8a1e82fd416060c0c967eccef4180134fd8bef855b43fbd38fd84648714c3bd617eb0bb9873cc2916164b04a58306c3b96250d0be485ae45b0217510fa98248c2ef1317d8b8d8726c3e360a9b056d8531c2fb61f4914ce820f244fb08790bd4856642de1347d8b7e8208a48fb1d910e584e1f63e922dd115884c1f61802081d0fa485d243fba1dc1054485eb417e933bd8b608570410f13dbd8b8d8726c3e360a9b0f2d85f6c396217910a944faf614a61c9b1fd282a6c3cba17db0ed38ac44561a1528965ec258410c23d44925ec200412c22b9c945ec71642dc530bd8bc18d2c2417b08c90e29856946e7b0a7305ca49cf63cda1daf0539827b410de3d3d84048284c389225f505c94e4f610021da10e3087a02427b38211dc64f8f615b61edb0aed87c6c1536159b04e38269c158e1ea7170e4d0f6100208c905b98522c607b2f2d0f40480f63dca1f529feec241c3a0e0b070f8d82a6c3d3609c704d382b1c2d4e2e1c9aeec77c42dca14c49ceec29343f3d29dd8400823244c4217290f4085fc42f1126dd8b0d8833275bb159b05e38e08265bb14bb055d85aec3e360a9b0f4d8269c158e2b110b538c6727ebb17fd056c4bd7618161e0b0bb982bcc18360bcb106682e527abb15230f618568a6abb0801162e878c415221e8110aec2dcc29e616f30bb9873cc3de614eb0b0d859ac419a3f50962ec302c665a177304e18d6c250bb2a310a9c4c176287a099b10ce8566c2c86144305e3859f2573b08610f404ce7618421e8091cec20043d0217611acec2dcc2ee615f29ccec522c2f91299d84d4854a2633b3b8d0fee486762e361c9b1fd287c6c15361ca70ed38ee345621229d9a4e8595c2c0a1e569a4ec24143a0a0bce9c4ec20042fe21df10f408958416e615e9108e49c7616e614f30bb9873cc3a160a8b108c4b4762b120ac49a8ec54142cad251d8ff885fc439dd291d84358d7b4423b177305388fbd25c3b143d0ff6820f43fba3b8d190ec510c2c86167c9e0ecdfb412712c1d84008232414021f410f6c820c43c0616030ab487ab26fdb080104ac8c984157a380d0f4048fb638920a4905f88b5326bdb08c90435871ac2ee61cf30e8582a2c56d92eed8b3582af26ddb1c5305a185d0c17452aed861a87bd265db1e71061a8cd3279db20ad106687bd42dea1fa304be8c2b261db1f5504fd82fec3e361e9b1e468756c39612b6d8be48e02417e21c489eb6c5414291d2d6d85258f5343891256d8f02876ba72db15050b174a5b610021fff0548823042e82366d8a4e82f324cdb08010f7a85bd4495a0c350bda8930258db08c905b98522c10d60c1b0be488334535a160b04858ccb439e61ef319d6c78ac3dd63dad8f7a85bd42f4625ad84be8200c157929ad8400823247a621e310ea8829a43d0208c10ba087bd466e21f889e56c30d43d012cad9a588d2b65c5a20ac9256c7bd42dea08351856c2ed4157920ad85c18560c15792f2d8ea885f226e5b08770a8b87ebc69621cd69996c302c121617730f798306c3dd62ecc9c96c58342f19292d8600850f4163217190b9c4b8b610d61c6b0b3585dcc39e61ef3060582a2c2de633a09a16c5f4c485b159d1fe64e0b652c2161a9416cc9e42915302d8bd4856444b993fcd85ae82f725f9b0a530b8d8726c3e360a9b0fd38769c7ca93dcd8b4e87d746b9b14cd0436497363e4617a90e2885d32639b16410e2c825127d9b350d049f4bb36419a1fa29b66c2a6c3b4d26cd84d385f4a759b2b0d0bd44ab3611b60b7b0e4482f12799b0a530a94853a42aba17310be987a7412a120cd8e29851cc4f412f4d8bb98746a6e9b1cb913a6c7c6c29753b4d8af887a02569b0a7105244cd363dea337105244f53615e61f0a96a6c7fc43ce2256092a6c27643df1394d8591827e2529b0bb305ae4c5362a520ad10a584f93629761fc71b26c550c3971264d85ae85f72749b1f910ac64a93642820bf51126c2a6c3a0d3c4d8b3085e847a89344d84fd82fec2ff61f1b0f4d8566c3bb61d5b0f63881024f1b1e5d0be94ee3614a614530429878cc2b6617d296c6c2aa42f91358d8529852c415d21d5b0aae87a6c2fa60bfb05b287d524d1b1cf30bf582e4a551b1f491946cb7444281228d8acd82f1a791b0c010b8d8776c491b16410ac8854a2511b0c01044d855ec2c821ec10b60871124e1b1f55040a85f4a561b159d0be94cc363aca1f549186c270c54a13d0d840e85fb42fbd350d8e268535a4a1b08c90ef4827a42f91310d8b0f8777c11ae0a4d19d04d836154a21109306c2b6c3e360b7a9506c7a742fa5320d951085d22441b08011b6c85de2581b1c5305a185d0c2b45380d8b4c854e2501b3c710b3e4c0363ffe0b930ef585dcc115616ab0bd5823342cba1eac91fac200438920a49101c88bd24beb081b0f798222a53eb169d0a944c7d63b8e167c90facb3443f453ef58e85829225deb0ab91e3889bd61286167c9d7acb3043bd52af58f4d85b1a65eb099d1be848bd62ce21e809e7ac3004134e1da70f8d82a6c3cb61c9b0e588fdd61722164097bac8dd43c2e3b7493bac290c2cf93b7590048e02256eb095d0a944cdd63e3609a691bac200452ea09010b80824f42e7a2b5494bac714c6d6a33b51fda88ad42e861f43051e854f42b462d350a7582bac2ee61cf30b858712414921471131a4fed6100216010e808d15456aa1e231b344ced6100208c90e2982d0c456a15110e88858043a02345515aa8788c58b136b5840089ad62a021f010f1e82cf45ca922b584008a7c438920a491a9a851c468aa2d350f118d7c43d021d210f108c9542ee6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f2505b48e35472f2085d0a8e8243413460a231bf587c6c298e17dd05ee8ffac3fbe1d4d056b4ffae2dda09ed0bef4dfae14a609a70e338a82a57d73ebd04ae8fe9247d7384116ac8a42a5bd71d5b1bc887a6c153a33d094f5ca3ac112a2cea90f5c51c41552094105244dbae7082083d054d85b1c39361e9b1e75c756c52152ceb8bc982fac11e608cb0ac24a3ae38a6336b1f358594c4ed608ee9bb5c208416d1276b8f7287f8c618236f299b5cb0343dde14eb0e7585dcc11e628ab04658599438e209849f35c714c54d61773060d889cc3ea52a6b8e8587d2c2b961deb05c9889cc11921c530fa98286c2c361e1b0479873cc3de60acb05a585a2c701224ab0be4886ac695616650e3888204172921ab97558d4ac17292eab857282324495617c91a558d4ac172a08c50e38821226957166514c5492ae6bba08ee9c55c56742e6528ab84648522c399635dd0be44bcae3eaa224b04fd8ae0456573be106004ccae14a61dfb0ed38b4ae6fe61f549a95c24544be236f29c95c59942f91292b8e3885f22625717d30b0a87d527c573b5104fd4b8ae38a6148b0b4585dcc3de614eb0ef58786c629217a29a15c714c186635b89c15c714c396616b305c98acc42f452fcb8efc87be429060b229de5c7ccc2fa52bcb8a9487ea42f9123cb9165830027b973acb0e294b72e3bb617db0fed87c6c15361e9b0a5d82eec3b8e1dbb04dc8cb2a7597094b060d89cca6597390b0a1e48b2e29621cb10e688fdd269970c1b1265cc9e42f4538cb8a7e8a32e3a06167c9865c50f414a615650acc8892c182a0a150bf2854a43bb617db041d87c6c1536159b0a5d825ec3cf61dc70bd38f1c4110a17d30b3e8538c1489224b8a1e87d547aaa09fb0efd87c6c1536167b04e382aec2e723c71055c827642cfa08850fbe829127b1708c90ef5889e42ee61c711cce4a62e38a61f53060d8286c2ee608f30ae58272c17ca0b949945c50f43bb60bdb0bed87c6c29360a9b0a5d871ec2ef61e7b0ee385ce43e0a0b990adc85f142cfa1f0304fc4b42e287a0abb0ee38bbd2721715991c014a42e180214b1123e8f82e39a216409705c305415a21f551001852c254171fb30be94c82e2fc61f529105c294c15b61edb0f8d82a6c2c7609a70efd82ba43eaa155d1bf9c7d942fa527f3860082f8415c2164099f9c53ac3f4523f38ed38f7ce561a2b1096f9c76642c8135f38b8d8726c3e360a9b04fd8ac447de70ba90faa4bbce387617a89b79c714c39960c1b0e628cbce3fc61f529179c294c175208e51a79c9e3417b924f38e298284c65061deb0bb98732c1836203d0e6249dce10e21d251a394adce18020a530af68faf42c820b710fa48e1f415b62a210ace87c6c3cba26cc9b39c76642e7126738aad85f6c62992a738faa82d942fa5227397998e1cc2f252c7396d98beca68e7179305c28e1ce17d608f304654c1ce18021ca10f9082fe25f671c530bc9899a42fd61fa319d9c73cc18661dcb05ca4b6ce1192151504b485e4c4cd20beb0bf587e8c11e61cf30ae187fcc2c160991051848ace180214b10e588734415a2248c9c59c300429621cb10f9085b042c812f338e92879942b092733959987d4a7667151d0b194acce12462b609999c2144396123338ead8abd410792d33860085d243e92150917404a4ce14a61f690b0a85d2415b61edb0f8d82a6c134e0ac71119c5f4c78670a9d05ee4b0ce15b614bb04fd855242e721f850faa480ce38a61753054b875dc581a1c7f05758cb4c39e60a61061a8d74e3c561ef492e9c77343d26083519984c74e3ffa0abc90e9c20043bd617eb0ff585dcc39e60af31aa14cb4e100214eb057587bac2ee61cf30f7982dcc29161e2b04858c50a5ea709990bc24dd4e16e616f30bb987bcc145614eb0b35873d43f46097d055e4e54e2bb21cb894a9c7f042c8131538bf78c2f42b5d3e538a1e8294c3e4614c3056187af4177a09ef04ec827e428f61f1b1f264e14e2a1216d105744c14e790617929029c77642cf93f93998988c4c287a0a530f91828143a2a0a9505eb82b5c2cae17d30ecc8269c2b4e1f1b0a4d852ec17761fc70f1d871ec157217391e388550c13b2177d04ab85e4c28f20a130ef5873e429f2177305748732c65c533138fb38d10a462708010e298904c28c61597047b8775c2c7e177f0f49829343bd61feb0bb982bcc16e6092b0f408c5842f6a16f49209c294c4c8617d31eaa8269c2b4e1da70f8d8526c15360adb0a5d82c9c2ef614a70f3d8a60c3e0a2bc31d718b0343afe1eef05758aec465053ae39a718785c60c532e384f885da43d8a165905fc4d38e100208c90b5887ac413621dc9058087e5c38ee09b7059b87494149a0a131941877ac17d617eb0ff585dcc11e61cf305798212c3996086b060d8232c15d6092b0b6282e142f463ced0b1c8300c15b1306384648714c6e460c1f0fab87f7c2fbe176f0e928ca0c3bd60beb0bf585dcc11e61cf30a458306c11961fcb05558546c3b9617c91286875c42cca0b950bc287b943ea60b1d0b1982f342afa15c3049a4dc8e100208c90fff8ef0c2aae1cd7056b8255c3a4a0a131941877ac17d61773047982dcc29161ccb0b5585eac11961e810be4878242f6a1d710b3287ab42f0a14990b2e87b943d8a16590b9c4ef0e149a35c295e1c50f43a121fc505e282a0c3e2535c38e928fd0c3a3e1fbf1d618ca0c172614ef0ef1874243f893ac38ef585fac3fd617730e7982bcc16e6086b060d82bac125631611e764fd0e100217930ef585fac3fd63c830bb9873cc15e6171f1aa1c2dcc2916160b04958c50e3d023161128685bd42a4216309321c765c29ee0bff0fbf878fc3cfe268305eb4d10e100208c90a8c87464106e098f04a7874942f261deb05f585dcc11e6148b046585f243ae20b8492c1c77ac65e217ea94c1c23c42a921d09044289804517a16449341c293475073c831541c74942f25328384928284c17253c838ef587fac2ee60af305b9821ac1256316112564fc0e115e247d0ec88256c5cc20a789581c30042962) (ReplayFast.packedGroup 6 0x3c4f8a6385b1c3e361e9b0eed8756c4565304f84d38769c2f4e1f1b054d8566c3cb61c9b041d8793c2cbe22b296c7c293c38be22b292c7c2cd4393a098c94c7c531c1079318f954482f3a431f17e30ff1873ba5d1f3a690f954da3e11ca38aa9347c232438a60a530a45821ac18361d1b0be482af43ea61de50f9982f8c3d6617d3042e856742fb93b0f84648714c2f261deb0bf585dcc39e6148b060d8772c70121f530f9985acc172a16650be487ea42cbe0a53049785ebc3c9e0bdf1ede8a42c3cb61d5b0f8d87a6c3bb60b4704d385b1c2a523e010be9856742fba083d04f682d7253ef155b133987e4439613ef78e298d3dc3ea60c1b0b0d85dcc39e61deb0e358c74c172534f78e298588c11660abd16eb82e4a41ef35f11dbb4fdde3a3a163297bbc752c11961dcb1a3b4edde3c2e257695bbc714c12960c1b0fa98248c2bca177892bbc9edc3cca17930ef582fac2fd617730479873cc29161d4b04658772c616e160f1a3bc232470120b950572827942e0a17c90e38876126f6f0b990b3e49ede2f6e3db71d1b8583a676f16d90ff187aca7b6f3b3710bc85e4c11921c530ef585dcc1016164b04a5821ac18361d1b055e87d4c2bca0be30f5985ae44cf2220d0ab487d42616f0801046485ac413621d849b9bc5e4c70e61d849d9bc714c3ffe17930ef585fac2ee61cf3060d87cac15d61f5315e08248c2c9a09c30ad1498de3ab614b09d1bc8fc45ee92a3784d488ccc3961223784008535439aa15010f8087e7c3a4a17930ff582bcc17e6092b05b082bd277af17eb0e7982e2c3b9635d69eebc749417252dd79c18821aa6baf08c90e2987ffc3b4a0ac904e485fa441792ed784648714c174a17049d6bc23243ffe165d0e34875a417292cd78464821a464d124d784648714c2b4a1e650fa94835e10021f950e2a8b51c4aae1cb7135a4ad5e4796095b1be88526c133a1f9117794955e2f261deb05f585fac3fd6081b0bb9823cc39e60af30f7982dcc1016148b04258592c3a9608ab0b5585eac10d60c1b0e8d8262c11961e6b0eb58772c3e560aeb05f98222c4d2e0a970ebb854f4581a3809040283014658d26979a8b88c5c4e2e1705164b8cf6c492d2c97840283014618d249784008dc5c618e34730b3888ad414421e809b8bcb71c684d27178400823242d621eb1042448c5e292a2ec70b82856126a2f2a2710d3870f418061d590b018780c3eb214d91f338568c2f46084d17738525417d23809047385f9c2dce1e670bc28739c10e209710f4487d342a2e16ad058b85bb457d62b2b14858256c5bd6149b0b4e85e445de52ee784008714c3ffe20e70f4088e9c2a8208490fa2877c410120b9506198d96c3ea520e784008232438a61fff0b0087b2462ce1f530f7287acc3b861c4d0a2685d847a7a0a5c98b3cb6043a8a22729f33c2814132a1d15044a8785c100208c90e2987ffc3d0223a70aa088fc410921df10be48d76c674e1f53041985c742c9a09a299d3c969c3d6523a78464889e4389214711eac4969e10021fff0aa08ab1c109121a7855e8ea9c100a0c0504ca8cb1a754f08010e29828e4464e3809196385d647a8a22b505a0851842a820b7d042487b0c2d721df10fa987d444311232784008232438a615110e888740415b2218905728bdd43ea62d810f3282e242f092a278400823242d6209b11a394b09e53e208489a13c2004404e0a210e908b5b42a71202793e385dcc38963c4d11c049f1e10020b73042587a043db2166114ba4b71e100216031af882d6417261e810ff58598450b92ec78400823242d6209b104c24ab1e3be23d469963c20043bd6081b0bb987bcc1096088b19a382b62618f08010ef58206c2ee61ef304258222c39b2334785108748438913d478404829725a8f080104648991c13621d77113987c94166e276b15ed8ff024c8f080104648976c390209110a8887444162208e70bf382a5c2c021d010e6487b2467b61c5316ed8f76c57b6317b0b29889cc3cca17930ef582fac2fd61feb040d85dcc11e61cf3057987bcc3996082b043585dac11961fcb0b9582eac2a36160b0ee582bac17e6092b044585e1410e209710a8b897ec100a1d1510838304c77f60abc9083c7b14101209891dfd82af4480e0aa30ae187a8c72721d350f7a851d2480f39791ffd85a8c289a14751c9c4ffee13461f0d040185bd42a693bfb8e1e87b0c7e4a38d51cbc824342a4609a292fdcbbec3d8627c11f928e354121a3978977dc2af41826397b05ca82d14389238fb0fd18e5e4289a1c4d0bb04e3ee2b861d350b0b8727456f61ca30401828c439ea176095bdc5e8c7272084d047a8305c66aa0b2d0a3a4e5ee162a1e890f624c5ee38a61f530ff189dac3dca0b930ef582fac2fd61feb040d85dcc11e61cf3057987bcc12961ccb0415822ac2f56086b0e8d8232c3f96172b055582eac2c161dcb057582fcc1256088b1a4087b142dce0809058b82334597614950f4485e125977215b0e1e888ec172a0a8505248739c1342213b04e1825f42c2e27590a8b85bb4393a393b0f33855346dd5393b8fff828c43946365a909dc7ffc7e4a1fa30a7a85d84389a149d0ae6878d244771fff044a85e1412e20989044e8ef6c154616a31f928223414ea16f50f1a4ef6e3ffe365a95edc97c4183533db8f928279a47b736e10eed4f76e180a1e3896edc95c4149535db90f5820024bb70a390f928a7ac2b7e08c910048e02441b60a850b3285e4c2f921deb040d85dcc3de61d4b044585c143be20848906dc23244cb63a5b0ff18e7c43dca0b930bb982fac399608f30f628232c3be217c90e3885e1242b71fff055e8588c6cb70a5d0f594996e64b63a5b8b82897c43a95325b84008232438a639f10bb982dcc2b161ccb04358306c3ea61fd30bc982fac2fd61feb040d823cc39e60af30f798232c1756151b0ee582bac17e6092b044585e1438e2167104b885f242dca1df116c087b1438920a050ef18284c18262d1b0a6a873543e0217610e7a851343d463978968dc20043d0223f1055e820843d86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31610530853cc65a61cf32050c9b743f457f218464852a42e520bcca790c2dccdc4214f2ab90c2b34a04265213d90c29cc3f4621f51b42853ac15d617730e79821ac2fd65521055e874945b71552185018f75aca436621053994484b2431ec304be87bd4ec826420a890c2af410d617730e928e7c2bc431d251f7b5b8862ee61cf30a758586ce0416621b1108528cf4431ffd040185bd412560af30ff587a4ac44364210b7a8280c14e617a305759d08639e617eb1eeb5908614561e2b0bb9873cc18360aeb3810c83342f4550218e9290082c04309410f405008610020a7322e0870f4cb8255c1040187ff417260beb0bf587fac11e61cf3057987f2c15d6092b0fd1873d42b860b410e9a557064cd217a2b2e0cf2a451bd45c18e298af6cda82165317159fb04a3830abd1f7b8932c10d57ec184008714c5b7257410abe85e4c3bd60beb0bf587fac2ee608f30e7982bcc16e61d4b0415822ac2d5608cb0575824ac3e9a17a30e7a82acc116616210f40829d42a820aad0bc297d06119277410b048e4aaee83170505c255d0610021fa30a7582bac2ee61cf30415878ac2fd61cf505c9858842fc60a74b6a0c714c3ea639f10bb9821ac157a1793159889f02d283384116e885d22e2836e41055e851ac11e615eb0b0987a4adc831ec311d287a4aec831c530515824ac2ee60af3060d87fac3ea608b30f49549062fda160eb120c714c387a1ec3053a87d4c2fc61e92ba20c2da42f9154418600850f43e920adb0b6d87b6c3e36149b054d85c6c138e1d9b0a7d877ec2c82167d0faa899c42f8147818f7a896b42de95b81855e8588c3ea54b81a9008298473e217730a458943410d62d7104008b6e411820abd0f188582c12161cf30f79878ac3dd616f5040185e8afd03080104648714c17d215612b008cb4c3f4617a320409d4042ee60b730f65821ac18362c6d0f4085324e102097d1aec82af42dea16230f1587d4c17ca33b2b840c200448e21e2117b850206b6021ef50b7a825f4100635d930808d5742ee617cb0e9a56c0614561e2b049585dcc39e60af305b98b1b42c161f0b14ee878c2ea0308c90bf98302c3a160a2b0f18829243dea17290e8682642c203080105b9821ac3d020abd0bf8825f45ee156019ddc87bd414561e2b0bb9873cc58da160b13105480643a61792b100c5c94124a1df6be00c50f414a614c30561857e2e8030ad90f62550061836161b0bb9873cc29d61c6b1fa8520061802143d052987c8c2c8230730e5087c8429861ef90f5c87d942fa60bb31cff4b7fe3e4639fe9affc7c8c53fe39ff917f82f7253ff143d0f918557429d2332b0f5c8bf2a4dff3ac319414ebfe39d22933060a859ba45ff1c9d0ba64f3fe3bf209f9045087b4249ff0a530f918c5fc399a1e5d1179897342fa617a90ba682944391a1d2d04718738c525a257f8a1e8e5fe2cfa297f852c8f1c262ff0c010a1e824b43c5a1efd113f85ea413821c8d04da489fe14a609330eb287b8a68ff0abd0b1185e8a70ff1d59055e4a1fe18021e83055c872e43b321ca10b2049efe3e120b5c9ddfc300439361edb0ba487d242a1235c09adfcf0fc3ea525bf9c1082ae2737f0c010b6087bc4393a16509f5fc2eec2f761f1b0a4d8776c2db615fb0a948bff42e912cbf91a087d22697f16a90ed487d24107a2f110f6d482fe14a608d30ace899326e7f38b30ba449cfe2ed215289d9fc5aa4546d2b3f8a58872c448fa179114404b4fe14a6331f1f4889d7a727f0a530f2d8756c3e361e9b0eed8269c17f6312b0a944a8fe3e361e5b1c59488fe541a17dc9e1fc570c3f452c3f954685d243d5238b3141fc294c3ab637910f4d82ccc67a137df8b8d8776c51013bdf8600850f43cb6155b0f8d82a6c2e3609c7055d872e415720b990ecc859f43fb21640936fc726c15761cb9196fc2ae42bb22df29e6fc73b416da090e9a6fc535439aa1cf49c6fc5134127d28df9f7b85e8a61bf1c530a318764c14e625b89bafc29cc6b71275f970587d5461da0bfb0e6887a6c4c6d2d5f8f5c851ec124e2fca9cafc531c57023c4e98afc5d1c5cbe3e5f8a4d8226a5cbf0b470ba387c6c29361e5b05ed88aca44bf083d109e87f7258bf0c010a1e87c8c28aa1e731f008569c663e149b0b8c87c6410fa1c7b0a938e532473f15e30fc94f67e16ea17f496cfc2a6c1576292c92cfc294c2fca151316954c67e181e1ded0f074fa7e10121ec4974fc20043cca17930ac987e0c3b060a130b828bccc693f1d850a6082662713f1e5f0ef687e7a613f3b1f0fef4827e3fc615929f8fc5e4c5e3f1d8304c182af24e3f27170beb4ec7e7fd61ded0fdf4cc7e134e1da70bd387c6c1536159b0f2d8726c107622b2908fc52ec52593e1f8e29883dc6f9e16530fe9879942f261deb05f585fac103617730479873cc3de60b730a458752c10d6176b0fc58232c3f960aab0ee587cac15d6088b185b8a3bc38a61fff0b0785ebc3c2e38091b2788fc42c9a27c10fd182af42d86083305fe899ba51df080104648570c2b4638d50a9185c74387a160f0f0b8e0246c9e17c905ca8b35c2dca08490b82859c42b0a1e810bd0826624cdf38091b2782e5439ca2f2f1ed7886bc7c0209a70ed385e9c3e360a9b0acd8796c3936083b0e588b63c456608510e474f6be1802143d0b6a87b5410be095f0ef68a932435f0c010a1e8f2bc53ee332f054d82c642e320abb0b9c4f2be149e1ddf0f17854fc3bda344d11f587d542eca2dea9797c200412e2178505e6875041269332f8a1e8a7dc15361c9b0ee388f2c2cfa1e5b04ad8756c3e36149b0f4d87c1c29f61c8705fd858343eaa3fcf05c687634393a1dd50b9a894c42fbd3fcf842887e4429c937cf974785ebc609e3e010e298294c3ffe160f0bdb8793c2cbe1e171cf885dcc16e6148b060d85e4c70121f530bf58206c3e661cf30f7985f4c15d6088b1b2788fc4761e17a30ad1859341386092f0fb28b82c7b7a290b0f2d8756c3e361e9b0eed85b1c2a521d2913474d93e100222790e248f62c2ce23b4c9127c526c10cd) (ReplayFast.packedGroup 6 0x70f10ef798a242bda51090fbf58a26a24208130fbf822242e92260d0fe25d2262f7e40890fff826fc103a15ed3cc8944243fbd70898fff823fc2bda5308a044c294c3ffe63090b0e8787411fe0bdd056382a6c3db61749387882bbc11125309a884825fac6130c010a1e9f8242e32089922849c3c43d1d55098be485b945b014509b08482224a2120b4eb484c5f4c134e1f1b108f544263a4a5f50b084c5d244c1a0824bf04c50f438a61fff32788525ce66270f10b779bfc42e920adb04ed87c6c3d3609c70b5d9ffc4a2420bfd0ffe82f8c2cfa17a30fa9853ac39d6177304798752c119617052bd8500262e4637eabff8c7ffccfe2143eb7f8c7ffc1112157f040994482cfe30801060085d2415b616db0f6d87c6c29360a9b0b8d8776c2cf60b7b04e38766c3bf67cf10a9494484a56251f10f4082dc452a551f1840083004287a1fff05fe87ff4140652b10b3e9908439ea7f310f40877543dae1fc11e468590410b217c0be78c7ffc3fca1fc50faa87c142aca172eb278d43c4a24144f1854d877ec3b4e270cb478c294c11a6242cb878c2494c5a150f185fe87ff42f4614eb0e7585dcc11e61d4b04658304cf6e14771842c85902f6e317053cc892dc2d6e37171060052dc6287a1c53040982f8c3ea61fd33dd8961c4aae248710ba4555c61802667120b8873bc2e121d0924b8c5904e2e315c105b888f445a1541718600974c43e1217db0b2082a6cace315c11685599c614a6171b0e4d87c6c153609fb0a6385f6c3b4e17d32a38873bc3cba0b0914ce82f72a8e31d09040a854a43d521f54ac38c50f43e924871856d8276c3e361e9b04e385aecaf62167cb7d8c2c94eda14fb18f2e879d42cd957b184a182ae429322f32bdd8c300414a6176f0fef822242e920adb0f8d82dec140e084704d385f4c3cba08150b36830942d421d74b4d8c2a6c393638b2b8d8c3004394215090a94826a43d5246b1054d82aec3b8e66b19c10872e28d630a530efd82b1c3b4e1f55164882f72a56308010ffe8280cc8421cf505a085bd299631e5b1def87c6c138e3820a258c7d24f1635d310ba4562c62a4617a2b458c30042a520a8905b88536c7cbe1640bf98c7ffc292e143f18b085bd2ee6316a9059855cc6287a0adb0aed87c6c2b3609c70f5399542e66316f3279087bcc3ffa2eecbe98c7424aba15d31860087c249ba14d3186008294cbfa21e4d3318859042a121f090a94826a43d520bdd0faa9f8c62f660b5caf18c576cb862159b0a2187a9c10a56631852987d242e9214f105b8854a43ed208e90faa82f74f8630b330fce570c6287a0adb0aed87c6c2b3609c70f53859f42c860852b418c306c2c3617730e79853ac38d631d30bd157f467c7a7750b7e8c753442814fd184a68cccaefa30aa726a88510c10a547d186008269c3b4e17a70f8d82a6c2b360adb0e4d820ec3e92174926e8c5904161255d185b8854a2cba30c010e5385a9c3d4e1f1b0f4d8566c2e3609c70b5d8576c2c8225bf0ae087d22eda3393d049c55b4611921e6516c085d142dca1d852568c75c42f9172d18eed8add463c162d186099fd4285a314f10a5a876643e9217c1103285b6aa9a3171b0e4d87c6c15360adb0bed923463e9217490fb882c242a5140d1854885c32fea365910e2957d46102617e3214853d463e121640bba8c7d24562209a911a851d4614a617db049d877ec158e1da70be9828543cba2d610faa88bcc2a514d518a1e8771c154e65518b3e8214c3efa1f92aca8c7c6c138d69518e4e82cd4107a14c70e6387c6c29361f070e4388d629ca30c01059a853c417ea0aa10b205e946138a15150b625a946108e4a518f8d82b6ae4a317e504ec8b904153615bb053d877ec3df21f550f5c85d946d023e70bc28c50f44b7e382104fe8514ae0a31e250a62541465e220bdcb028c5454162a271ebfc8c714c3bd60beb0bf587fac2ee608f30e7982bcc18361fcb055582bac125617a30b118200c3ea61cf50ae1820cc2b9a1d34b2c8d0a442ca651c0bcc8c785cb9215991840082dcc3ee614f30b798dd4c2ee608f30e7987bcc2c421deb06158586c2cd66241055e56a4616e64f210bb987ff43bd61e92b148c570c3ea5429195ed9b502f923161b0fa9572462b7e6490b648c20044a1a32d30460878c2c92308010e2995c8414e6586126b0914441836161b0bb9873cc14561cab0a75877ac29e614ab0e3585e8cf2220abd15ed825f4124a1cf50f4985884e94208b30f409b9042a8225d3055f51446c02279118e1e96446100208c90e929970473e235f120108d0ac2ee624bd133485e4c29161d4b0e6585e8c17d61feb04018300c3ffa08f3057987e2c1196092b0e7a82d043d02099906108bccc2f0a17050eb887b142dca17c8b008c2004a7c264210bd1853ac15d617730e79820ac10d617eb055e825f439ea1621312054f86100208c90e2987ffc157e62e1041a87b0c13861f533b20822cc2d661cf50f49858843bd60beb0bf585dcc11e61cf305b982aac17561dcb0f4085504179a149d0594872a43a4a0b94b170c2004157a086b0a35871ac2cd617730479873cc3de60a2b0e558552c3ed61e4b0b7999d843eea16210f4085504bc4277618e29820cc179967618400873d416821e81041082884bc421c530b298e7c42d7215150abc8548a9ac3592124b082afaaac37a21321085e8c2dea0aeb05019d08292c356610b7a828ac125664210bb982bcc10d61feb34d082af2acc30801393087ed41006642127908f2b43de97261855e821ac2ee60a2b0a75877ac4cda17a32f108714c2ca639f104929c502b0c354a10fd1853ac39d60aeb0bb9823cc39e6148b0ac5822ac2f56086b0ab58306c15561e6b0a8d878ac2fd67b21281082004d5421cf5061a820d43d020abd041083084144249a134d0c7ff43d2549a184648714c3ffe090305f18204c3ea6375f0e2e85a542a2a1f150b1982da4163a17c8b550c20043eea16210f40855043a820b7d055e82ed4119a1dccba50c5cb4119954a185b9853cc2ee61cf30a7590282d143)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x427984d782d5c185e37012b5c531e614be1c53215c8247cf0f144799ed687e8af0f315bf0529981e42b3a17d30f99988e2c0f30a530bd482f748d6214910bd987f4cc6521c3d16dc8e7c42ee6082b0a95926e4127e0c010f268714416ba1641059687f042f261feb0579829d417be092b0e7a526e6100208c904e194364b57141b98a1e87c8c2b3a1da9299c8d1f410f156b9afcc9cd649a520a5f395c56ae63f461f0d1b82873aae5731c533e1c934e485730a6305a98565c11ee30df0bc985b0c3bd617eb0bb9873cc16e6148b0b05852bc10020c01299c85ea4292214510bc8859043bae1fc1128687a043c6215410ea08d1caa6730a530ace876a42fa60a79050a826e29a7315bf2d1c85ea417ba46b10fe98247c9271693998b091e02927363290bc9879f42fd61cf3057587e8c2d8609c311868da3c13c624ff3d1cc7934127d5a398529856742fa61f33048f988e685221c3d2e8c5f0e614a60805050282254deb21e0d3fec9c0e4cfb215570fe79df642d5d70398529879bc295e77d90eeb5ff6614a61f2f05378275cefb30a150bc88eb32cfb361d93aec876a417ba46b1042e87f4c7dee25f121ecc714c10d60c1b0e8d8dba4157975d9852985ea42a3a159d0be987ccc142a09b905e78fbf414f161d98a1e8294c3cfa09c30b3e85e4c3bd60beb0bb9823cc2a56172b05d59f3642f52151d0ace8ef2c71a97cd98400823243ffe14910ed491ac43fa660d91b478278c159a089d04469436616220a0cb06cc7c8c184617910bdc881c2deb347590bd48a94411ae0a510b2b51d6614a6159d04ce85f4c142a0baeb9acc294c3ffe1eff0aff8527c3ebe415904028281438de172f0f6b828542f220b310be985ea415f21533053c5056614a61fff0bc9877ac2fd617730e79821ac15d61fa30bd19d164387a09c3214885cfc2e5e1f33052885f4c2f3a17a8ba2cc294c3ffe63291dd087f4c7d221c6eb42cc77ac2fd617730e798522c3b96250d05ca57e66109a4d29146253e663ffe08050502871bc45661ed6bdccc5cbc3ffe43990b9f871343dae17910e5850e6614a21d9d0bd45766610e20b7104d487dc42d52799914625166615364468bcccc2004ae321d252c4c93a64f63214d5056a8797cbd3317931a18877329d331c530fff8718c14c61e530b3f85e4c17d617eb0479873cc11960aab05d582bac3b0a1dcd0ae682254293a090d0a8687e8ab1331c5305a185d0c2f2617eb0e7982bac581a09a3050282134767e09d6ab8cc20042a321d1913b95ec66bdd2481905e88ecfc3a9a1d2538f49e8649a325d198bdb9e6449e514d198402826543a2a0895060085edc3c2e092f0bd790da42f260a9b05f58726c157608f30b208232c2bb217850a4c85ce2f4331c3d25f4822542f261deb05f585dcc11e6152b0ff98232c2e5617850abe87a643c2e0bdf05069fba4622148198e929c7a4bfd26be9200cc5edcffd3799105ef57fa62eea7be935f485edce5921e1727949eaa2f7d31c3d25f49afa6140a14d6a5f4c714c3ffe2db921488594c2f260beb0bf5823cc39e60abf055582eac15d60bcd0fd18270c293971e984648714c2b4a0ba51b9b5fba63d2233e0af74c3004109a492918be820f456223b3f0faa85904298e1cc7054d934a43e36149b06038741c3b8e22410ba487c1c390e1f09055091da4287a3ecd0b069cda4171a0afd0b3e82ff4157a086b0bb9877ac62623dd6a3b4c50f43cfa167d1cd2856d4e6d323311f6654da63fbe0a4d056b50da6180208c90a1e8556c158e4469059882f74173215510e68821742c82171b04cd87c6c2b360adb05e385d242cfa09f105fe82af428d61c6b0479873cc3b160a8b3a20549a6287a1e7d04e1941a429324469054d8726c15761dc7176c511a62ab61fbb0efd82cc410f20af90faa541a616fa178504b582bcc29955fa98bd196b24674a14eabbd4c300414a61f49056d85b6c3db61f1b0a4d82a6c2e36179b04dd82d1c134e1c3b0efd82b1c13721f55050a82be411f217d30ace9a3c42f5214510b20879d43e121ea0b754c7aa42eca1f490f5c82b6c3e3609babd54c232438a65e2924948f75c3eaa1deb0bf5873949a5217730e7987d242916086b060d82bac767e17c9055e85e8c29ae09e90b11874945f661f52b794dadc43de14f2985ef87934127e1d2531948570c6ebd5b2984a189dd2d6530a5305638769c6e220bdcb194d9704fea14329860085c24394215f90f0a534a614a60adb0f6d8a8843e360a9b0bd98269c7be549298efd85fec1536159b0f6d87b1c597d5e298f5482ea470f94e29a11482a6c8d6209a90b4e87d242db615db0a4d8566c2e4e1ea711cf508a63db61f27055387d24b1921f92ba14dc0a415361edb0ba487da411d21f551a0182f72e0531dfb056387d5439d20bdcbfe4cd24487920a9b0f6d8eefc2e921f690faa857ec2ff6149b0acd8791c3d8e1f9d05ee50f2614a61dfb0ed38c4aadb934d512b9882a6c3e9209a9235851726394e0aa70f5387c6c1536159b0b8d8776c168e0ac70aed87d242e9209a92b64d74c47f9966c998b08abb28d930c010e5082a22b59317a30f598bd3429d572c98ef182a94d0621dbf34645f3262e920adb0f8d8776c130e08470a948533412ba1c6cac64c7dc42bc568c9ba44851542caa76893fa4583263e9279890ba45fd2614a653490f0e82474e11270f10577944841026097f044485d24d4a21c6ca9a4c3004287a1fff34a485c64113208cf1f008569ce1e2149b0f4785dec2f896949acc4909247c0209a70ed385e9c3e360a9b0acd82b6c3936083b0fa485d24ba62798939245a9265a6617710a945c926e1e251210409873ba84931fff387885bbca2420c010a1e8714c14a61fff05fe8204c17c6157f0fa9822243fa61749056d85b6c3e36149b0b8d859ec16f6098704238271c134e157b0fe2830942cfa17d30f82826cc38da166d0a6685a8415c61cf118e65e626fa622240acc4d44843ffa0a03040999084518a081d0af687f7c162e59110b7a5da26287a0a530fff8558c3bfe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb0b6d87b6c13b61f1b0a4d82a6c3d36171b0bcd8716c1376147b0b3d85bec3e0e084705a38249c134e1c3b0e9d855ec100e1c870bc38219c2ab616870b5d82c1c2c8217d30fe990d5414be0bbf20aa50d5638a61fff05a185d0c3dfe4d293bca821342eea1e7504d199c9415d60acd0e79856ac15d941558b27850f43ffe44550a4f856749a527795042685dd43cea4de50ea687934ce4a167d0aab8587c159a0bfd050282bb4135638d10ad551156287a1fff364a9de54287e08ed0a3f87dc4173a52950b3e855d43aba166cbbcac3004287a1f230ace934a49b2a17a90fb899c942aea14a10b3e82cc471e254650ba6536561802143d0f9185aa4852a1eb9234a99c942aea14a10b50859f4164615f90f0a984243e0a14e30b9985bf412894695a94a895fc39c61d2d0b9987a34136952959c788238c3a5942958f91829442f22174cb64ac7ffc2eea1e753392859b4159a1f7105ce82bb42f5209ab0ad585dcc39e60c1b05758714c3ea655150fff85f94d62a1c6f040297452d62b143d1a5f937943a9a167d0ae8820e43d415d158fff871bc5782084d3dcc554563c2a143d0eae93794f7ca167cb48ac3004287a0a530fff87c241112164123e885c6c11361c9b2a6885f4c3e36149b054d87f4c3cb60adb0a9d852ec3ff609070a438531c184e0b270fd387bec110e1f490f0a821c42ee209a90b549af9428fe08ed0a1f9ef942cfa0943055c85bf413fa1732bdf2c77647a815be58b3a859f2d7cb0bdd1588821742f5a084d20f287934f3c95de58e298518c13254de58a1e8e3c43fea1f7d0bbe8da3af3cb49e51c789a79612861ff4a4f2c50f42cfa1db5052187fd283cb56652bb293d94adca4ee58f2f823b43f3d56e5afb291d94140a0995044a82a54a9ca09b7060b85f7c2c5e1f5721b4855343bbe0a3529345539611da08770a8b8735c2a5e154d223490da42a7e149904e185f54a0d15f6584a7823b4109d4f658b3f823b42c7d57658e8f823b4183d47658a1e905942cfa09e31b4785b0c3f4614eb0e7585dcc11e642650f35995945fa2297eb2b2c7c8cdc4a0c23223485264157e08ed05be828d43bbd41658f3e8e3c4a8ca4665371285be4166156658e1f823b438fd46658a1e909942ee614eb0fd185b0c6d1e09fd0b9c5099638a6086b060d82af43ea6162321ec551961786392cb232c294c3b664864bc32c300413f62d410efd5219618020a53335285d2415b61edb0f8d82a6c2e36098704238556c3bf616870563859043eaa0a150bd9871b42cda14cd0a50879d4ab4a169d05ee556963ffe1f230f7f857fc292e09770fa78527c3ebe1c6f0a1f8201467621ed70598852c43f220b4cb352c30043ffe1f090b2085c6ca9a21f1b3a5282b6c298e17ad0fa4826a417ba09beba52c300414a667250f8d82b6c13f617490faa87c242f661641044d85a6ca9a2149b0f4d8511c3b0e35ccb392c30042e360987042385904299a1f09053654c96138e1dc705e387c6c1536159b056d85f6c133644b0b292c714c39960c1b0e8d87b143ea60c030f59544961802164132e897412fc4b153f04b6874fadc4b0c010f9185d34150e1e870f8d87a6c2e360b470b63859044f7e0bdcb112c2004727a1e810e4c854e2d84b6df92612ca31418027ac504c082dc43e920adb0b6d87b6c2bb61f1b0a4d82a6c2b361c5b05a38271c134e1c3b04338556c3bf61687056387a9c3eaa4d2924e28294c11a670850f09828548d625e310ed482674d38a59c58ee882cc2d38b1f230ba652716287a0a530be9856742f523c8d276295b142cf94ec58eb18dd842e6556c5b4788744cbc6225ccbd62c294cad0a7cc504699c2143c264e290bb89bfe2f98b438521228294cd18a2241044482a6c3e8e0ac70ed38d0b2d18b45452ea285674be8950c59c88850f2c18b164105ee9fd166dc2171aafa2d6d143e1226e10e219ae1417ba1e9b046382d72b68b0c010b2092d162e36099b0f8d8566c29761ca732825751614a67a050be987dc4134e4a510fa45151614a617710fa482b6c2db61f1b0a4d859ec134e157b044285f4c2ec61644bb22c232438a6148b041585aac183617c90fa98517438ea1eacb122c5dcc3955424586008294c2e920adb0f6d8576c3e360a9b0acd85c6c130e084705a38269c158e1ea70b2085f4c2b3a0bdd05ae8744cf70a1f9305b185332f70b1d130aba829b2d70b0c010b4d85aec2c821fd90e5c50e16287a167d36028271c2b8e1dc705e3856743e36149b054d8566c15b614c70ba385f6c13361f492b6485d22dd0b1f3d0e1f880cc13ad56858a1e85af4e10a6c050eb185674a50a45c90fc954a16e20a37610b998bf343f4e08670a3387c6c29360a9b0eed8229c2db660c9348287d22e10b0a5304699b7243b6615b30faa877ec2ff60a9b0acd87b6c3d8e1f4904d482f72d60b0abb0ee396412e60b09fb0efd87c6c153609c73c82574162e36099b0f8d8566c2976650585e39cfe28a0b61090f0a5e4161576590585539cfe2d20b17492e988724ae20b0c010e5387a9c3e36159b0b8d8229c2bb616410ba487c242e121c92bd02c50f414a617d336028269c3b4e16bd0f8d82a6c164e3102b602c300414a617d304d38569c3b4e1f1b0a4d82a6c15b614a70e4d889049aa2174927a88724adff31f4927fcc2b6c13b615db0f8d87a6c2b3609c70b5d87a9ce7f3143d1c109e14410a61cb90541859f2dbf35d990fa482b6c2db61edb04ed87c6c29360a9b0f4d85c6c1376098705a38271c134e1c3b0e9d85eec100e1787051385c9c10ce155b0efd85a1c158e16bb0faa873943a4a164f0fff9c3e4137d54f98a1e8294c3e460a79043c854cc68f948f9857c826e2e1f34d290426931e4100a0a0537ac9ff64e0721e0d213c98de42f5273793abc8555c2f221fceb9bcc739c2f221e66b1bcc294c2b3a17d3050a826e483720bcebabcc5ea417ba46b10a48821743fa617930fff877ac17d617eb0bb9823cc39e6152b0b9582eac15d6527904d18fbdc141a1f0d0446828d41139527984e182a8c87b1) (ReplayFast.packedGroup 6 0xc150a99826e4cc5a681cba0ec29942f2a701d32369aca43eca681d8e738593c96d9701da2b68297c2c9e08c925b682f24152e16170539946b439ce69ad19959aca43e66151d21d65cfb61802143d052982c2412ba0bdd2fb6955b4153a29330be99cb44e5da38530b20853c4296a76ed0b3e951044ce21e51337687df4157176ed9ae8859d43fe966ed8a1e859f4a88214590fdc8250c3bf972ed8600850f4137209d104c093ec43cea1651058985c4c28da167d044287f34105a17cd0ffa853f42efa1e450e3c85392bedb0a530a669f324c8da1f9d0a3687d5411a6167535b6c7f9411254b6d8e66985b4bad9536d860a8a7fc3eaa7d6db23682f72badb0a5f26b65b5b6124a17cea6b6c56fc3a4a6a6caab6dff24153a7428a2b6c294c182a29ff1c2987d5417ba0b333136585b614a60a0513d88595c182a29ff1c298ccac3eaa0bdd0469989b4c8d96a6da296829942f2a091f2e36589b6180216410a7893eb2b8db0a732236991b4d6521f650497591b6f8620a52a236c300414a651ad34d685f4cd6521f330aae85474c75a38530b2093eb6296a152d35d687b8c2aca08450f2885f02d75b143d0b5e87df4a75b0b750ffa58eb6127e43adaad68570c3f461ceb04798546c2c6555ad8e2987d4ca8021c3d3efa85ebad35b0a53049982ccc125951ad8600850f414a61cf10a7887c142c82150927968539411a61fd3049982ccc57860bdd0b168217453fe08b50b3e82ff4e15a1c533456950043ea61ee50af282abad15b1f6f057282ebae15b093f0e29950043ea6218f2d648248c2f5d4f2d860087c8c3eca332b11059aca42aba16d10a5082284145a1ff505e28d74429264008b696c50f4296a15f5045a994b6d70a167ca296c294cff921f553a1487f4c39ca1ce91499830542a6609b933168247cc31a0a733516598b6180254f90a3c87b042ca16a2d84648b8ac2f9217930b329a16429ad7c2daa7c8b3f42ca16c2d8fe4874a414e673ccaa16c58c4c0420a30a216c7aa4175215a928165a0b6287a177d0b7e82ae2a05b1f490b6d87b6c29360a9b0e1d82b1c45e617a8abe6c5d8c2fa567cdb1129db44727a0b590a9c82a64157973cd852987ffcdf1a17950f5482ea43aca176504729baa43e920adb0b6d87b6c13b615db0f8d8526c15361e9b0acd851ec130e09c704d3870ec100e17870b9382b1c2d761ea70be987cccfa9a17752a66828142e5e16570ea6978a2a99b1fff2c6682134bc5209beac66c52bc123e0a5325a6978a445e60bdd0e66856ccbc620a5f29a68593c2b7e618d0e9296d3685221c3d279452d363ffe172eb9a6c25343961534d8f16824b4116a1ee2bea6c7ffcea9a22f30b975353679fe0c00baa6c7ffc399a172f04648294cbc520bdd042682eccbf1a678d2626820143a2a0a950fe7874bc39ce1e3705e78802413f209d90be485e4c2cb217cf0b04877ac142630310f6253136100208c906179c1341102148105e48565cf3220c16b826c7f3c295e148f0bdb9724417bd5f8db9fc968d2df1b6c2526129fa34d71a28c4b3c6d6e343fbe08ed0fdf56e3616da34fcb5c6dce34b31a16beb9c6c7dc42d3a1f49056d87b6c3e360a9b05a382b1cd1e246b0b2c6c203417ea08fd0eda566362ada0abeb4c6c75fc2ada1c7eb8c6c21dc2ada1c76b0c6c54bc2ada1d2ebf46c2cb4a64a44353cba87c2411125d0d398687d5439ca28c5052991c3416e21f490b6d87b6c29360a9b0e1d85e1c158e4f0d3846856742d3a17d30ed996432e11b0c010bd482f7413821fad0ed6878b4b2194f0d8529937d4caea1db30be951c3614a66465336a85f4c2b3a6fd4b986c77ecf0ca0a9b05b887b6c3e915d0d854385a1c3e360a9b0b8d8776c3db65d310fa45643656e61e4d24068294c3e4617d3336a8567416e21f49056d85b6c3db609db0f8d8526c15361e9b0b3d870ec144e1727043382b1c160e08850bd482f7428a2288d0bd693794184609e30b995203614a608d3050a9919416e21f49056d87b6c13b61f1b054d87a6c2e760987042391ac42d763dcd0b3a827d418721cb8befac714c3ea621791a65537d614a65f75046982854c8ca0b710fa482b6c2db61edb0f8d8526c15361c5b04dd85eec144e155b04dc913d49a5246b10426876a42d3a099d2a7c95d94acca4f65289a82014b38a5f6527728b80c2c5d44f58fff87bfc2bfe149704bb87d3c293e1f5f0a1f9a8d438dd5f75852987ffc2fa666d505b887d242db61edb04ed8526c15361e9b0e1d85e1c10ce16870b5d995d4287e62350476851facaeb4d290ace8c0b2f2eb0a530f9185d2415b616db0f6d8276c3e36149b054d87a6c2e36179b0e2d826ec28f6167b0b7d87c1c130e08470453870ec100e1c870bc385c9c10ce1dfb0b4382b1c2d760b070faa87394518a4d29042696ad4f76a17d3336a8567416e217a90e2885644c76a174cbddac294c11a617b32358871b42d3a14ccb1dac3004287a0a530be999b542b3a098105b887b442f5209c10a2887b043d727ab50536937943fea14cd0b3e874b42e0615030e71857e43e0a4504bd5ac27d415715ab58600850f414a61f230ef1876cc2fa61fd30ace82f7410ba15ad05d6902d416e217a90e28856441382174d0ffa93794519540b5860085904e06a143d2d1a95d94acca4f65209a85aa49daa143d0e2987c8c2d7a38f12a328224c2e9a17e5289a82014e26a092318888788c3ea60a5f0b2795002e26b5fa90e29544d63f5e08ed0ed7504d6287a17a93d1a85af4112617e50ae287a84126215d0bd1ad3b5428795a358fb88c5fad46b080519d887b5c2b2259c4b11ac3004287a0a530be999b54173a17a9294a87b045019443584d391f443e361f09241ac2b6c2e9170358ace9e754dfaa17490b6d8893cafa96fd5860087c243f5a60c4abeac3004287a0adb0b6d8276c9a521f1b0a4d87a6c3c9a171b040382c1c2c821e7526f2859f43b6a1d030ffa5e756287a1f710fa485b6c13b6149b0f4d85e1c10ce16bb294a93b562cfa1d030541872e2cdab0c0105299a4542e92))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db90faa5a68ed6520b653a145c68e2f6e7990a8d1c2814674258b0a0d1dee0c10017ea384008714c2f6e4f230a5e872f428c61c6305a98565c2c7e167f27b287a4c3bd60beb0ff585dcc11e60af305b982aac12565f230eeb9cd0c297e0bd50ee6873d43dea16210aa087a02be470a0533648874a9e471d250b2793d0c100a0c05050287454112a7f43048f82f7c80460b2d221a9348c11da5a22a691c300439ae152f0fd79cd0c61965e430f8d8796c16b60adb0a5d82eec2c8e14c70fa49f40c3de21f650b60857045c021738ad11c52142f261deb05f585dcc11e608ab0fc58232c155608cd2f2187c6c16b60adb0fa4821c43de21dcd0bc287904106a0998a011d9e349f8647c339a18535a9f871c5305a185d0c4cd209a2a3e1daf0c157d7bc38e978c32c10dd6bc384649c70c2f2608710eb8877ac3fd61f490bb982bcc15b6148b043582fcc12561f1b24618776c579571c38bc9877ac17d61feb0bb9823cc15e60b730ea58732c1156086b046582aac17e6092b0bc2876142e0a48c33a61874fc119a0bd50ee65d30e100224ad0509875043d0258c38610828843d8948c38400858043a020b1705b0892b2fe871f9f0f2f823b4446d4f4384008247cda86678d3ff49ed0e29aa1cd50fcf8d5c439e973438aa688d44d2822a8d1be89a6c2ba8715c331945b50e10025e430f8d82b6c3e92087130a18535415aa1f9f0f2f823b4bd316143bff482f7cfc8708ed055f5790e3bb6163b0a9483004287a0b0904ae85d24f9920adb0f8d8281c130e084704538533428da1c832a21852843ae9544385748b584d6d944438bba85edc8f0558438ea69bf44551a6941054d8726c3db638b3161f8796c6c063b50bbc1c71dce31a5f5105c951e0e177e6382bdc1cd27c2b095b838a1e82aec3b8e2d0b3df28dedac7077f0311a882a6c39361f5b0e6d87b6c180e1e070e8387d242e9261833d415260e29de1cef28c1c55b44cd161838600853c4777e16410a9482a843bb60bf50f8d828b4531d7a8386009720cc90616410f78854242a5229d10fc28b42ab90764830600850f42c820aa132c65920e180209810ee08cbf417ea0b75058482224ba6223db183e5fc0e1802084d0f2687534fe3a1f490ba49b40c16121f090a9485f6c15361c9b24b858c0e3ea61fe304c95f40e14a61f9d1a795b40ea37a677d2afe9880c7d7e720318658300414a64ffd0fb485424ff9274290faa854cc13f615fb0f8d8526c2e36085b0bad85904737e15c10b3c5c80e3a1217e5106c5880e2f2a156506009fff49ffa08e90a8494ff43e36171b0eed859042b822d0b054d877ec128e0ac733185fff63a1209d91945854a29ffb0c010a948776c17b61f1b0a4d82d6c29b61ef104c082a22a7fb16470a639f5b287fb3af50b565f7f62b861632aefec5c7c3a3e0a730ab69c7a2abfb0c010a789abf42a1268bd0b20828b42e36089b04cd87c6c2936159b0a5d8241c2c0e0bc70a1e9ef942cfa0b7534f25abf6180215290eed82f6c2fb61fdb041d87c6c29360a9b0f4d8566c297609fb0a638536c38f617470e4d889043b7617a70b2091b243e42577d1f3887d52aefb657d052959df614a6797d355e955b42a521ddb05ed820ec3e36149b0acd827ec298e17470bd387d54cafb0a15344e888caf2fb143d052987c8c90fa08e90fb485da4d8fa66bd05ee8531c398e1f1b0a4d85c6c1376147b0493853ec5a661eb90f7c853943bf21483046982c8ad8fb143d052987c8c3eaa7fc904fd8234c3e3609bb16af521f618021f230a948776c17b61fdb0f8d8526c3d3614bb04fd8591c298e0a5b0a6d871ec3df617470a93876ec3d7279bd0faa85f94142a0a890f9090ca4f7ca0b22bcdec294c2f2a646d26a68a53417b951bd93d88297c2c9e7b9d0bca9c2f43f9e0a730f979cd72cd7b6f9d32368b4cc57021646b55ec294c39e26cbd1ddf9a2f415360b330e7d85392d97b15290eed82f6c3e36149b047d8531c2e8e4e5cb45ec23a4a0a23bbeb85ec55943eca7ddd0a789a4f4ae7a15291ddf82a6cd651573d8600850f43bb617db0fed87c6c15361e9b048382e1c164e1c9b0ac38771c2c821ccd05509b4b43fea162d0fbe87b8ad27b0c01052987d74145a643d0a948776c17b617db041d87c6c29360a9b0acd8241c2a4e14a705338726c448217a70b2085f4c15424bdd0ffa87ecc6ba21492b21ec3004287a1d090a848eefc2c820a9b0b8d8226c3a4e1667199587c6c293609070a5392f743f6614930e418d7443fe94bdd8a1e87c8c2e4635d1044187fd2fbbb0c010a1e87c8ce5ba646d0b238791c128e15470f8d8526c15361e9b0eed826ec140e15070fad8516c10f61e270a94826e43de239bf0a84857043b82775cb96ec3004287a1f233dae823a42a126b2905ee82a6c298e1cc70e4d8781c3a0e1f1b0a4d85904137617bb051385b042b821dc104dc9dd7638f208230b5e85df4a7597b5d8a948776c3e360b5b37945cd7614a67a5d0a948776c17b617db0f8d8526c153608fb0b238531c2e8e4e5d30c6991b417ba0b5d0f998234c29ca258136b696d329cbb0a530e788539411a60a9d1fe65e97611d215092e2e8eefc39e20a9b0e7d82b1c786614e4ae2eda1745a660b650b8d8726c3e360a9b0b23991b4d651685d86009be7417ba14c7056387c6c1536171b3ace5be7614a60b333236853943a8e159b057d5ee7618023ebf2ace87d5413f61dfb0f8d82a6c2e361ddb0a9485424eb3b56710b205567614a61f690a948776c17b617db0fed820ec3e36149b054d87a6c2b361f9b05ad8591c298e0c270f7d85d1c3b7617a704dc9a27417ba151d3e1687cbc3f9e489d054e85f4c3e660a7331d687994ab5a1e2eb44edf8c414a5489d852987e7411a61e1512c09bca2fe3b0a53056d85b6c3db609db0f8d8526c15361e9b0b8d8716c3bb6163b04dd851ec2cf60b7b05038261c108e09c704938229c134e1c670ecd8216c2f76157b0a7d85e1c3c8e17c7051385c9c3bf60ac70b5d82c1c2a521fa939f687334c2da741d3fe487d54e852) (ReplayFast.packedGroup 6 0x484b8400824e4701a51f2b025c522c8316177304e18cfcadf170a530bed820ec1536159b1e8885e9caf995b8b8eed85f6c3e360a9b36c554e2ed4921f48b1c5c200411920c090534950b2db1714bb0e539d62e3b8e73f8aac5c55b4c651658b9ddf87dc42a51798b84858b1743de616230f7585e8aa3171e0505828795a8317148b054585dcc39e614eb0e358d1faad1708010f18828c4104208d0ad45c2fa42f116a8b854d8726c4fe5728b8bf282f12a5170a9d05ee825742a521f71221694a5299171edb0e839582aa9170a530bed82b1c3b4e1529158682f729117173506065c22e3c5a1dad05a45822e2a0a1e36a045c3004287a1c9b055d8741c3b8e167d197e8290c101a09750b4185904178214b8a985c5f5cba164d0b3e85c7a548fe55d0b8fc485a5428914d0b8e8585c2c3e1617730e7982bcc10d60aeb0495911e2e217172527055442ed3e60a52b085c2c14d85a7342bf05c54a42a121640b705c25d42c814e0b96dc964846d09560ba5f987d242e921f7130c15682e14a617db05638769c56221fdd054e85a74e3e55c0ba5f99102ad8171c530fff85ab4395a14b30b2e5102e7c7a3fdd31f987d242e920a9b0bed82b1c56221fdd04d4823a42a514ff38b3a879d42cfa1cb50b2051fce3b2a20cd060d8fb644e3d4bf3860085b842fc21640b1f9c771c154e46f2bef9c294c138e1dc70f8d82a6c298e17db0ed38ac443fba69f384ce87a74e3e737110a94547ce2ab21e80b0f9c714c2ea60a970ebb8b034505a3808bb79c73843bc21640b379cad3447d946f38a1e90bccefa2145304068303439061efd0b3e50bce643a143cbe79c59f43ac617d2b679c2324183e09b7060b85f22c9e7080105398260c3b066201233995dcc39aa0ad50ffb8557c3ade0809050990ff42b25577384009a5ccbae671730e8c85bdc3a9e168f04048284c2b2628313d28575ce161e1d7f0f7782fa4aae7097104048284c2b2625f504245a5ce129e1c7f38b9c2af410d6146b0b3585dcc11e61ef30e85877ac159616f33939519ced4e61e0f0fb687efad4e7156d0a768243ae4e7080104649d1cc88e61eb104d882cdcc0a214c4ba39c2c5c13ce0a130ac9511cee0e61e0f0a7787efc101257b2b839c2004ef660be9187895ecc1492251d27d9c79c43d0177b39c988564aaf670be91878871228f670c010a1e85f6417b24bb3a3b8859f2e767143d0bcc87e64ca5943b38f7985bcc61e15db3b42c8564adb67444336598213446a20a9b0e4d87b6c3e921749275985e543ed27ab30a9482934389a29d10eef53acecd661f551b018f8aacd672c3f121882f7af56717950fb4854a43bb629d10f8d8796c71661f570a268235ad9670a733f5195b4cb166098f060f9db4c2e3d58b38b279384cfc26611337699834c100a0a0504ca8225442067343299982db4136e0c170eef876bc2c5e30cb269954cce162e1c770e9f821bc3a5e7bc32699d04cc182a15290eed82f6c10761f1b0a4d8566c298e17470bd395df282675e332ab688362bc670c010fb29a0cc2a521ddb05ed85f6c3fb61f1b0a4d82a6c3d360adb0a5d8536c38f61c9b0edd87d242e9214f13ffe859048d921f211f385a0ce180208c90e2987ea4777e0ad1054d8556c127615bb053d8749c53fe332b359482cc470a61f330a8e852443b221db92c49859043bf2171b051187c6c13460adb0ae187d243ea60871060d8786c2ee61ef30f4585a2c5b196ed38fcf82db42abd76d385b69384aada70c01052994c94886a54d1370982b6c3db61f1b054d8776c2c7608470e3385a1c158e23510a9482c2412ba293305ee82ba4153a6a930be95834e18027d930a948776c17b617db0fed820ec3e36149b054d87a6c2b361e5b056d852ec13f60a870a638536c38f61efb0ba38726c3b7617a70fa485d24dc2614f13f099844c44821641236487c8484a673430e4e8840c17ba083d344e87d5490020bdf05b682c5c38ee4452a129c2f7c16da0b170e3b874fccf267853355e87d5288a730bd04375e14e14a61f2333c987d54c7261f65059885f4c2e9a21030fee8c2f417660bf9043759e4eaefa1e15344e87ccc17ba55ad0a8e87994875963938faa82ee42e717d9386008294c777e0a9b049d85a1c158e1da70b3388d44be26556d0bca9124ca64a54d1058482574dc260ae905ee82b6c153a1f1b0be98211cd5277c9316ff85344126216410a789d24af927143d058987ecc1106166cba49c50f42cfa1eb52a205124e17be789385b685afab1271c530a75873ac2ee608f3060d8546cfbfa1f52af89c3004287a0a530e4e9a68cd17a7429359482f742e921f6504998257415b616db04ed87c6c29361e9b04c38271c3a7617870b5d873342c5a69ad0ee082ad472fd61138b1f82db42efd7e138e1f82db43afd6e1391e0830029c270bbf0e929a84c180a5a13048f90062b4277b4304005a84e17be0a5f048f9884aa427689d0faa5884e90261cf10fa482b6c3db61f1b054d8776c2a5269a30e4e955b42aca092ea409dc68c100a0a050e8a96f8ce6861c9d0b2b9438c2a523bbf3a1482a6c3eca6b28adf1c300438a672e33e7182d0c2e861f2f05378268c15d61cf30bf593b8c2a521ddb0bed87c6c15360adb0e4d87d242e9214f10b20889043e126ae2a771ceefcaada0ad1054d87d94e4a247513571c7bbc65061d7eb971c2014140a1d1538b19f38e4f6216572871854a4777e3aff054d856ec14f6168705638749c6bfe2350a871c3004287a1ddb0bed87c6c15360adb0a5d8726c3b8e1f490ba4853c413e21641112087f043e121ca104ab82b5c2e723283050982e643bd6167d0bb982ff410961ccb3a005c58ed0c63bbf2ab68ebfc1536155b0add829ec39f60ac70e939c98c29ca0bcf054e8a7fc17b97263999587ccc2f5e1c53056882cc44cd21db90efc8288c13462bdb0fa98570c127d68638600854a43bb60bdb0bed820ec3e36149b054d8566c3f361e5b056d827ec298e1c7b0ba38726c2f4e1f490ba4853c42c821f090f9087284166209510bd795df43df2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15bd0ad782b443dc614b10b6e858b2eb7745bb05529196c2c1d45bba79d96aec8cb651bab4ddc2aec104e15430f9c546ee2c1e17ed0a8f8535c10221ebf0fdb8245c3b7e165f0bdf9eaee3c9e402aad5dd196cbe766f3b0400851dc10fe1d170f3f8553c12be0b1f053f8735c6ae208110f7a85bd4805617d50fea857b486d61e810bda87efabe771e0f379dcd5c485354f3bbd9d8307417da0abf291d8583af6771fb7376d8245c2f7e4a3b0b2f958ec3cae16570aeb8755c14ae709b35829cc14968a5b8b050682a6c2a561d2b04a382b1c2ee61cf30515853cce0d678eb0a2b558ee3b7e5a3b05c79cc14a3b55a3b8f2798dac125d4a3b8b2f8793cc875523b85ea87bd41456092b0bb982bcc16e6148b0f8595d6ac87777db0f2b8595c2bae1d57384d828342a561d2b0bb9873cc145614f338359ae6aefb7143d05298acac2e361c9b04cd87c6c1536159b04fd8729c3b4e0bc728ed9e76c118614c30561859bc99b608aebcedce084d2b608530a299fb6c2f5d51db852987e9410ca1f54bf6ddd32cceb6092eb76dc294c2c3a1e1d044b85d3c2ebe1cff0b7f85b5c17ba14c7056387c6c1536171b15959ac12d9b73e0b05985336e3f765e4b0bb285e4414f144db8e249836c149158db860085d243e92663126655436e13b2728ab06dc200411921c710b388b6a2deb778cb25a296e2cf935575baf2d87122ceb717db0add829ec3bf609470fa382b1c3a4e755b36ad9f56e2a525d5b860a8a7fadab71fc90bb29484aeab70a53322582f7411a60a1537a587e72d2b71c9b1b66983aae2b70801046487fc45e91415b8b4385d34b4155e5b840082324f4b60a48bb2dc58643c321457232dcd5c4b1357a5b85388cbb45b516a5b8400979acd0b620cd060d8586c2ee61cf30515871ac3dea16f50bea87f54157a1fb50f405a16e1002726b0f7a85bd42faa1fd50f4087ed4157a086b0bb9853ac3f4617a30ae197882b7371c9b15955ae6e9d361456a5cdc2004140a5e6b18b09966ce4d6776b0f7a85bd43faa559b8a9087a02cb371d9510668306c3c3617730f798302c1456168b0f1885bd42d220a911c0853a6ef1960a9b0bed877ec128e0ac70ed39e3ac968a60eb04d08735c85370bd50f7a5f26ee60a5c9b854d8251c158e78eaba4dc23241386334119f0852a43d21589b8f7a9c1ac2faa436ab84dc232438a61fff3c0d8515ca2361ef50b7a9c1ac2faa0b730fb9853cc2de6271d0bb9823cc39e61ef30a7587eac1636161b0b3582af4176a080305018268c2b861f530f59879a414b9511b8400823241456162b049585dcc11e60af305b98522c2e560bab0f85871241492421b0f40857c45255421b840087ffc3faa32ed0ba0851c43e1a170d0ae182272f03708010e2985a24183a78cb054d85f6c3bf6094705638769cf1d6171b044d8266cc1d61f1b0a4d8566c39ae14bb0e538529c178e0bd51c1087bd410a614530515858ac3bc6259f3a6585dcc11e60957056b82dcc3996086b060d85cac3cd6151b367587a04c5d60abd05fe8724c3e661f532975c570c7eed62eb84008270c67c21f4105be5b3ae3c121ec50b2c853643e72664b055e5e3ae180227f33f359b0b42e9266313f05583ae2e36099b0f8d8566c394e0bc735355ddaea6d6250d0a4582a2c2ee61cf30515853ac38d64478a9b5d9f2c2c61636bbbd585eba86d70b730a7985bcc2ee61cf30f79853ac3bd6161b0b35945aab2d7092b393582bcc152a3970a8b5c2af4f0d60b92a0b5c20442c1d7e6b860e93fe2bcd754a10ae18714c29e6215d2790873cc2c467c90ad35c5edcb9216a6b85f68e084b995726b8e29828ac3c5664210bb9873cc10d60c1b0575951ae3f4609c30ae196e02f0d71c530ffe82f8cc52209a2b835c200447e21ef50b7a85f543faa35d90f4053eaed85a6db2bbd5d86ac996240ab056883054166243ab054d82aec3b8e6b2b2c5550eae127615bb053d877ec3a4e1da7259587d542e36099b05dc87c6c2b3614bb05e3896fac3574cb12055854a42eca1791059887344b1560a9b051d856ec3f761dfb0b138769cd69644690faa85c6c968a1d99247c98de43e360bed060e82d6c44f958ab86008726c15761dc70b20876644b7d40ab8a1e8776c2fb61f1b054d852ec3b8e382112df872e417322052b595ce08472a54b2b8600910ac142a1f550bb2854a415a229ff057482cc4e8961db918b8514ae14a6442b0469828543eaa17653236984aed6521528a095c214411620ad10b06854a42eca099d0bd4820f4171a158d0be1830b42b69722b8bb082922a457143d052982e343b1a1e9d2885823f42fa6167d050a8d74288570a530be98ccac3eca0c1535a5854a2a0574cb11999580ae2a0a1ce6a015db0b4d9657fcb8a1e9022c128615fd06065df2e2b86798b0fa959f2e1816160b04858ccb42ee61cf30f79821ac675963cbbd10990842f4616f505758280c4d1975cb8b929572ef3960abd0ffe8264af3971c530e1e8548c11660992b8e5c207416cd51cbbf6582d9ac397658b0fa45072e3d4a440abf65db0b488855ecb854d8726c95954ecb86008769c663e0a9b0ef08738460715acb8ec885902d597510b0fee52b2e180208e104f085902c5974d4b0a9450b2e10a674cb0a295732e10a668cb0a295332e3ee27e0aba65c50f414a609130e899f3caf1971c9b13f99ac12d197143d052987d8c16c6167d0f0985f4afe971ff127d957d2e57d62b2ab7a5c5d943ea94f4bb14882e8aee9717570ea68217ace9715c10b2051d2e8f661cb8bda5c23bc2fca17aeb5a5c30042f2244690598876647c15434b855d9d62afa9715d90eec92ecada9739dd05ab5352e47e60a52baa5cecfc5519554b840282814151e1c8f14968295c2eca179122cc82aeac2971f23055d8209c6c995e4b8bed829ec2a520c150568877e2cc9709c30a4c82df2f4971ca70f5387c6c2b36171b0eed8576c8961424ba21a8f802f897143d055d8771c6f6e1738ba25d32c43b220b30b225d522c182a332abc25c24e49096387eb425c23a416b9) (ReplayFast.packedGroup 6 0x1505315390e5e15361dfb0fa382b1c46a254a70fee87974dab545978a8f9e65ed2ce7197054d8741ccc2d71978ed39425aa32f0c010a1e8241c160e17070f8d87a6c2b36171b04e38276c3d7616410ba487284b6521cb8a94bc8a3413356297b1b39a59c7c0209a70ed387c6c153609070ee39a19a892f0bf504838741c3e360a9b04d39425e7c0273a6b04bc776ceece17dabf8bda59cd22d5f1786058a2c49e2f177304358bc7aae2f0a8b208b8e3828e2f0a5305c785d3c3b9e6908a58bc294c2c3a1e1d0ba7873fc2dfe0b3f05ee87934298e0ac70f8d82a6c2e3609c7308b5a45efece73a73ef982a6cc22f1d0722335045e7de22f1ebf0bc55c415515e17840087a046b3a1f60bb0bc57e410aa17f8b30bc771c88cd4617bc659cc14b7167e6b25a282a6c2e921f4904a387d1c158e4d30b60bc200411921c6b0b35873cc3de60a8b0b7985f244c421e80b80bc21ac38d6166b0bb9873cc3de61d0b054585bcc89b557e785298234c3d3a684b05ee56f9e1802143d0f6d822ec15761dc7055390d2c9aa217490b3e8514c3c0a09fd0a5c872843b8a0c38b4f3c7ffcb5ce09190ac787d3c399e09cf0e2785bdc2f06084f0f26820742c220aa53c7356b9eb1ce2f1f2573c7ffc3f1e1fef0faf8537c3dbe145f0ffb85e0c154a1f9f0f2685844f1cf7f6731b35639e3ffe2f1f287387d7ae1cf320b0ac95439e3fee17832e535039e2aaa7f6785aa8f804134e1da73bb3c7c6c153609073e5351d9e393a0b35041e83034449a0ac6b9b3c797412ba62cab1b3c7934fbe673a734b382a6c3a0e6866bab3c7274166a162cb2b3c294c12e616730be95659eef4e69678e4d8fe94153617db0ed39442c56217e678e29853ac15d617730e798306c2fd66302a333c2cd46dfa6950ad33c7294a7156a678a75873ac15d616eb0bb9823cc39e60af30a458232c2fd60bcb2b688264a88cf143d3bd396ca4d0cf0c010a1e83034101a17350f9a9fe9edc16167cafd3c3034101a08b52df25de9ed94e0c00abd3c5c9439da34b8a3d3d2fcc3c9a1c9b054d9ce9a974f17db30955ce9e2fb60ac70ed39ab2c56217da786009da9c3f3e4ea73c659f9ace60a5b8b054d85d243e92155b04a382b1ccc6251250a8487c84ee621528a753c5e0ccd4d76a78ea69d52cb08566a7bf65900aa8d4f17250bc19684ab54f0a5305638769c446572a790a094a9e153662a78e839f29a854f76f306005f29eff962d0aae53c20743f3d6ca78f7087f842c8174a78bb2854a2a94f4d4b11a85929e2c32305d2e055e29e298e0ac70f8d82a6c3bb650a78f6d9fdeac14f08010464858c43c620a910b488c0f2ee4f1d4d0a6b55c9e3ffe098f05f79449c293d5b27852f8593cb24d4b27853482342e64f1ddb0bed820ec3e360a9b0acd8729c3b8e17a735355549e1802143d26c39d31c2c815927a8938a312d24f33190a755249e15b6083b3fbd5449e1472091f29135049e2a0a1fcebf13c28ac3c56092b0bb9873cc15e6086b057587fac157a31a90bd15289e2a461da2b913cdb347c0152278bdb9f09ac44f0a050ab094c2af84f4b9b32fd826842a3e64272a13c2c146a3964278a6b878643f6e0a73381382a94880d7027bb2382b342f7e4bc6a013c2e1c2f0e1f870f8d8526c1536171b0eed85b6c2bf61cc704a39636a978f0c010a1e92b1c108214410b8887c441122099705988796c12b6155b0f8d8526c1536147b04e385eec15761d252010820143dce0ae73b63d6b1c2cfa1dd90afc9eb1e2a061cb8ad63c2e64d05a1c78a563c7afc998d72c78f8d82a6c3d36171b0f6d8756c6e7e1f48a663d631c880d74c78aec87344f8961cb90a8182fe2b18f16890bf6876fc9e8d70c7840295a1c2cde08af0a789336c5ba21f48a7a3c3004287a5e470eb9855cc7c027907223d8269c2b4e1da70bd3879e43e36149b054d8566c15b61f3b041d87d242e921f7132c5854a43f0215bd0fde874241872614aaf23c597cf5761e4f3e035d91e880e16890b2f9011a8c8f1e731f008269c2b4e1da70bd387c6c29360a9b0acd8796c15b614470a539852c1076174904ec82c2411261529043685e4439ba1cb0a023c2a4cb2d609173c8387afcab0e1e7f053f94a1cd60e16550ab98f804134e1f1b0a5d82eec184e63fb0a979361e3b321d910b3c5561e1002143d052982f5439ea16213003879042f7e528704618530c15861ebd05de9e644ad0f0c010402859bc115e4cdb054d8726cbff6614aa943c3004d60e3e0104d38769c2f4e1f1b054d8566c3cb60b5b056d8726c10761641278387b743e921749352487c84ee621ef0a783c3004396214b10a6887c842a5216a90aa45ac1ef322402b0e8a82254152a15ed1ab882afc10020bd50e7a85884c00e154138e15e41e1802143d058c85c643e32174f0b678773c3b7a087d30a582a6c2fb60a7b0ed38f804f32208052aa582a3c2a520c15056887be2840f1d410bc25f01e3ae60c1d3c659cc14b7164b45376d9726a880f160f11f8979ac152a6ffaa403c3004fa96143ca803c270cba856007840082d846b3a1e80affdc57642c816ffb91f88798416e614f321b585dcc39e617d50bf982cac3a560a0d3a4d58fee3e46682d04115f7ee3e461ef90efc87764164575fb8ecc8764410f165fbb52d87fe4100a09950aca87454112a0a953b2d9d6ec28aa15550f39875cc2ae6151f05299196cbef608570aeb82f5c2dae09670bab8295c28ae17d31ab88269c3b4e17a70f7a87c6c1536159b05ea82b6c3936083b0e6b89fccfef717ed30e557dee18020a5331bd876c4176216290fbb82bdc3fae17d304088269c94a21548b1bddb5ec6ae21ef505ea82afadaf71ebf06008583c2fda081120bd85c443e2209970bcb82cc47c0233750f2d505ee287a0a530bdf911ec28fa1c7d04618530c15861ebd05de859bc115e3e53266d8551415361c9b0e6d87b6c777e614b0ba49b84c8d91447b8600850f47c0209a70ed385e9c3e360a9b0acd8796c15b614bb05c382c9c10761f49149687dc4cb161cf10a9485b542baa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ced0401871d2d4df51af2cd785e4c40121deb0bf587fac1036724f0bb9873cc15e61ef3043582bac1256088b0bd187e8c8f0243af25d7830442b6e0a17042f8513c3bbe0a1f041f828fc3c7e6967256552ebe14221fdf060798ebe701266f2a1d7dbcbc10ae0bd70bab8295c3aae16d70aeb87d5cb2ce08d6acd7d9e342ada6a73060882b5aa35f7eaf33c685844d4e57eaf84648714c2f2620090ef582fac2fd61feb12c19c93c4a1a17730479873cc15e60b73040587f2c15560bab0b058772c15d6092b0b18878c43f465f23321b8532412d2343d05ca830cc52d96f2f8b8b8259c2ada305310048285cdf6e5b2f8b0885d9ad65f16e90f0c85d542c3246730bc9880243bd617eb0ff58206c2ee61cf3057987bcc10d60aeb04958222c2f461fa3138f91e04ba9e5c2f33178259c88ee1766b317d5d3c15361c9b291785d5c14ae77a70fab548be88ee080f0f7b9de9c181d5c2fba17829dad85f09170fdb990bae85f085737db87f5ac85f73cf12c19d1dc2f26678d0ab69a9cc169e1d5f05bf825fc3efe1f1f0b0c9293c2a0a1d2eb3e7c2c14949d47cf8aaa8f804551a1749151f8269ae79f165f0f279bb3c3aaa17b71a4e9c73ccb9e156d0f02821bacb9f179310049c93c453a250d2a3b9b2dae39f678d278785814453a162f1829874badd9f754f0b74878642eaa09550b0c919cc2f2620090ef585fac3fd6081b0bb9873cc15e61ef305b9821ac15d6092b044585e8c3f46271f2ea795d3c15366f4f25a793a3ce91e5f0eb7a7c7dfc17ae6fb7044755d3e14a617db05638a4842c3a1e1d0aee52d3ec69e447721a782b5ac69f170f315350d3edf6e15d731535753e3e3e1d5737db85fdaea9f151f0bdf9b43cdc9e16770b6b825fc2ada35b9182988024a00e083f37db918dadc9f470f25c79fe3cf49e1db739279de0af49f544f0a769a9cc949f0aa521eb5c93e38a61deb0bf585dcc39e6086b060d82baca8d617a2aa27c5e4c401217eb0e7982bac3f465007046b874fcdf6e5eb705075fe3ecf1a17930bf5873cc15d61fa328038235c3b6e1d3f1d618777a971f719734b3980dc15361edb30db99e342f261deb0bf587fac2ee61cf3057982dcc10d60aeb049585e8c3f460a23278785edcad1e4e8f8fef9a4e415ad568fba4797c3c99ee14550b2a855542ae61e731f008569c2f4e149b0acd871ec1076448eba47dbedc3eae23f112565123e18021f490ba49832460e668b10b2087ea411d21e411fc957c3e181e30530a2b53c3e3b5e15370f2b8c14c10dd470f85bb8575c16fe156d1adc8802460a66fb7051f85c3ca00e7436b687dd43c3b7e410eba87c294c2c3a1e1d0a3787774298e16c7059787c6c3d36171b1e755043e42820a9b0e4d8741cafee678d0bc9877ac2fd61feb0bb9873cc15e60b73043582bac12561fa32a078f804c81e500724075503e663e17aeb207c5ebc881f4e771e2788f2ca86e283ea407c777c3b6e0baf0e9f892b4663e23f11f008283c154a402aabfbd0fdcb7ee3e013c7b824fab7ef09a7276587c6c175e1e5b27e882f3a87ef6df71f0093b2c2f5d6df7b4fb87e8c138615c30bdb98ca429da5ef735395a7de15d651830e79871dc2fd67477048797bdecd4e08a50bd78f13c107a151d217b873ac930608f30a8d9e75cfcce14953efe50bde3f4609c30ae19562c2d7d4cf7855299a9ae9ef0c010a1e830349fe6080cbc7bc783491ee08b7333b523ded6ee60f704d2999dac1ef6f772fbb9675cd96d5f778eab999dadeef667705828294c3f4a08650bfb82a9440a27ca6b5bbd2c5ca6ee151f34b354ddeccee09a530bb82c7c29da747710048960c70121eaf2233951dc3c0a09c70eab87c6c3cb623cab0bbc7274107a14c70f8d8271c8ccd4e7791e58ad5c767e37d0b33bd49dc3aaa0b550f2a85414962e08af3f8b549de3b7e7db6b13bcb384516238e1263b571de3f220b911440531de61e25f56ba3bc53b42f2554778a7685e4c88ef1deb0bf59cedc2ee61cf30f38829c416e6160b1a1e8c3c42c616fb7afa882e4c3bd6081b39db85dcc3de60b7304459c56caf6573b78ef5889e4c76f177305b98c3c2fb6f0a5324db858743c3a79b7258b877742aaa6056bcdbc5d5412aa60570aee526dec36e0955304b8a482c36f42370a1e506de2c320aa50ba457ade167e1cbf045f82ebc3c0a0aa53fb399a9af56f0b8f0ba785b3c3b9e0a4f0f7b82a3ce32e0aa50f028b67ad96f143d0529918dc3f4a08650e328267c2f3e1e1f0bfb87abc154a1e05315382a6c3f760a7b3f1b85d243e925d370b8d8266c3e36159b0a5d8241c178e7be50b3e8250c91155d37b89b87c7c8a6e0b1f0a789465c9ca1453786009460c2f460a231839984dae26f0c010f84984de2c822cfd04175f8de15b609db0f8d87a6c2e3609c705839119a8c6f6a370b7f96f5c2a1d6a378a1e9d0dc2e1e088f0507908dee32e6297054d8290c128631f4ba1bc5efcb7ad543784ce820f2c86f08c90be495a2c39227f2104be824d2e06f1fdd04748c5f2c06f148b0e4582a2c2ee608f30e79853ac3bd61f6b0e359572c2f455bd78edf9f75c167e0baf05528781487af7f673f655f75e14a60aa53f8b858743c3a146f0eee87814c0ad79d7b5339f99ab3af76d70ea187a5c2eee0acf0f4f8737c29fe0bff0f9f93b5e3c9a7996bb6bc29ccae2e5f17128697d5c13427a39048b850f414a670d7366b829f43da65b56b66bc3004287a48d70b6a87b54103e175f056f9125c38bd48d78edf96d5ae1af0c010e2087ddc176e1e4d2dab57d5e11921631171082d442f926c1713108bc7c78a95b5786008294c13424c570ed882ec42f620a290b1482bdc176e1fd7049b87524154a1505056d87b6c5442387d0f8d82a6c11ba1c9d0f4e82dec134e1dfb0a3b85f4c3cba17b30ad98749414ee1fc50faa855b42e6e0a6505728284cbb654c578bdf8294c80ae161d0f0e85d3c2a1e0b2f0eee82a942a0a6057a95382b1a80af479705c78293c3dee1c8f38cb82a942a0a2d9ea3cbd165c141e1e1f0f1782a94fece) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81168c0c3004287a1f231c2082a6c39361edb055d8209d8d0209bd0bde8550c154a41b70e5c82ae43e921ca133a569a063b9e6beee340d017c154a099d39a16ea0735021e17282f66a063c9e17bf0b078597c1002143d0bf6857b4157e081105528d7c42d7e17b70f0b85e4c3bd61feb0bb982bcc10d6092b40408790417221e810e5885ed43cb6095b0aad82bd43e36149b054d820d43e0e09c70e4382aec157a160d05fe8aac42cf98081f380b2c042eba1e9d5780961fc3961af018f2d8e4fc3e3617950eed97f7c56061528f380c7e4439621e5b04ad87c6c29361f0704038721c2c1ade00e580c300414a6b9012fef87c6c3cb608fb04fd8531c396217dd0a74854a417b617db0a4d82a6c2e8e1c9b05ae9a2742c8208d30faa822843e422c331fe76e406180214b1389f8796c12b6155b0f8d8526c1536171b0eed85d6c3db616410a9487bc42a121548ef00c50f4133a1f91236f8e9339c031deb0ff585dcc15e6086b052595b7c1579a60184d08785cd97e0a734d00876fde8019a018400823242d621eb10ad885b242fae17ed0af6821dc38ee17930ef582fac2ee608f30b5585eac15566c0b0fba87733e8031e4f0bdf8597c2a3e1fb70f5f82c14d0fe1e0d292082afc2c1e15ed0b5f88024a30672ff357f85ebca81e395f14fb82a6c3db62cbd04648714c2f260aa50ef582fac2fd679910bb9823cc39e608f50a7a8212c2d5617ab0435855ac18360aab0ee582af4102656ff0b2987f4c5a7e0a651d6b87ab413e22cd70aa485f2410e20b1d05e655bfe10021c530fa98fbdcdf7e57beb57fcb2f449b273beb97fc200438a61e7d1af8820d4497a17933cbf877ac17d617eb12c185dcc11e61cf3047a8202c1096164b04a58752c2d5617ab060d8746c11961d6b0a8d8772ce0fe16530f618fc943a821e810f328308475ae16330e5687ab42d9a0a13176b87612f2ff143d041a8583c2f5e540f0bc98a7dc154a0beb054d823cc39360abb0ee3879ac4796167d0f2d8256cbf7e1dd90f8d8526c29321cb90eed87c1c38ce1c8705be858342d86522b2c3fc2144125d687f9c6f921fea24e093eb83fc714c3ea615e504919e7bc2b455fbf85528f1c2df7f1ee504818288439b157bf8e298294c7dee1f5321ec821743e66223eb9dfc232438a617930ef582fac2fd625830bb9823cc39e614f50a458212c2c96094b04358306c3a360aab0ee582bac157a3ba10ad19aafc13ca15e50be487d4c3ae27760b55fc23244db226790ebc8883428d21f5932ef82e52d97f0a731deb85e4ae97f091f325f552fe5b723d70b25fc593c2b7e673ebc5fc29ccc3e62c0d0a7582bac2ee61cf305b9827ac2e1617eb11f888fd41725573fb4938768ace7f1e1705df924faf67f08010464829ccbbca37190ef58206c44f217730f7982dcc2916088b1c0487124e2b6177f0b769927c2cfd493fb7ef82f7ae27f14b10f2d8756c3e361e9b0eed858ec168e09a705fd85b1c2fba4a3f0a949a27466194a3f8e74823a46b19523f86008294c2e361ddb0b1d8269cbfbe16410a9485f4c29123560bc1fc711c148e1f1b054d8556ca07f14b10e58900fe17221f912fefcdf7c18016fdfbeef87e843cc217b7052f820043d020b730a7985dcc39e61deb0b0d883342f257ddf8bdb8297c14e67c9f05399a27aabbf1e0d302f5977e11921c530e51830cc2d7217790fa98accc2ad21eb30b0185b62bdbf5b1f049f5bb7e13b24edf8bf285f12edbf16a5335855b7e16b20938b36fc5a84101946df8ada82bf417195adfae6f8963ad5bf1f91174852b7e5eea1daeb96fc30043b621fb1057b9d37c28ed5cdf8e439b37e44c2083ca66fc79c45f7174df8e4e877b4166a1e2d141c8ac42b1bf0c010a1e8294c1422595f14fb85f4c15361e9d0e4d82aec3b8e164111e5873442bb21e5b04ad87c6c293609bb0a3d87c1c390e455f0f5c87be43f2a1cb93df289bd28abf08510fe18a40ab2bf0a150600850f4142229f7054d8726c3b8e164111e5873442bb21e5b04ad87c6c293609bb0a3d85eec3df20bf90f5c8748cb70608510b3e871542f860b990b3c5917e10d61c6b0bb9873cc3a160a8b13dc5c17e3a0e6176a82fc24fcc0bf144d2d935017e107a3e390a6385b1c3e361e9b0eed8756c8f3f14b10e588534445116b9f8b5298e7a973f7c9f055f5ce7e3b4e0a9b2dcd58e7ea0560bcf14fb82a6cdb3f1c9b055d8771c4b7e38212403872e2f33f09a7198f87c6c631d499f8a648d9b2e33f0b730a7985dcc39e61d0b054598ebadd3f080104648568cc3e614eb057585dcc39e60b730a4585c2c1492649f0e2450a7e8a3e7b1ebe4fc2004119235f117dc880245232649f8f389127e14e22da8bc4fc5c942c1d589fb8ad87122d13f17930ef58206c44f217730f7982dcc2916088b1c0487124e2b60abf0b7685afaf63f1d25368f56c7e3c1a144d0f0b9449ae63f14bd0e5e8565c11ee5de53f0f87c3ada3f164f052f8785c2c1e17b7208f5147e3cda1ced1e6f85c3c111e150f0f7b97d2ac23f0a11050f5047e2f267e1f8ef58206c7b1617730f7987ba416e6088b1b275e87e1422144ead0fcaf6c2f2608c90e29877ac17d617eb040d85dcc11e61cf30f798522c3996151b0ee58222c701257ef0fa987b943fc60b950b3285f243be20849054282b12afdf08c90f328570c2c66171d2a845afbe18025eef0a1e5cfbe3b6e144d04db58fbe7b6e1e650bc9877ac17d617eb0bb9823cc39e6148b17bb5e7be119216b90ee18addc7b96220d0e1e8ba242ad233b6af77c5c646c196eef84008e02412e220d71b27821243a82339cad77c200411921c530b29879945b0216e50be4875c4163a0aa90bc28e3543e821ec304cc5e3bec36e67cf1f665a3be8f9e76a6a477c785ca6de40ef0ab685afa81df17930ef587face49e1773057982dcc125617b714628c444f4720bdf2f918535aa6df1fff04df90dbe100208c9361782684d65e6a6f0f58856c41602718d3bc1871dc3bd61feb28c197d442ee60af30bd1820ac2d56086b060d824ac2d5a) (ReplayFast.packedGroup 6 0x332d5f70c9434c14ddee18a82827db3dc3d96104d0a95851dc1cee190668d7c31dc317570539beb843ff2165721cb98a9c3eaeb7c111f87eb866be223f10fab986dc11aea2e1054d8741c3b8efce12045bfe84396a0c0cd170f038585c30a73392785e4bf9c30c010e4d82aec3a0e1dc73fe585905ff4266df0a5c6d386119217c90e48823441061a4e18400821ac38d6166b322f85dcc39e61ef306058742c151616f30e2487a04119215f157b085f2381c371971f6660386100208c90e9087a043e824b2704186bd86100208c90b94851c47a6a0830ebb0dfa049a16575af3b0c714cc14e77cb199661d86100208c906058742c3c6216310524871242e5217410f10829a44ac193618e8585c2c2ee61cf30a458582cc14dbd618600850f42daa1ed505fa8217b9ac3099b1d6e88673eac30c370ec78295c3deecaa162b06958614e68560e2b0c29cdf2c185619af88c3c3f2c335f15cb0cc3c4823dd96185399047b32c30bd171d08793d42c1c9618ef58206c2ee61ef30e658222dbf427050d0b0c3004287aa2610b6a87b55bcc3774b042f82c1414222a4ce730c304417ea2a4d04838541c3a0e0b070f2a874143e36149b054d87a6c3bb609a7042d8556c158e2b1104ed87f743e9209a91e66689876f421e5505ef87535d8c1bc618f92877dbb8c315c30f328fddbd8c30a115630c3004287a6fd1054d8726c15761d070ee3bfe8588c30c0d0406a6184178215fd3fd3661861802b061045c85a842c8188618400875044739b0618a1ebfe84181a080d045c872d42d06167cffd0d6ca42879bfa1854e89e33bf431685042467e86100a63eef7d0ece84183dafa18ed78777c120a83a0fbd0ece84387db7a1d9d082f7baf431c9b054d9529c46a20a151af961e8638a60b430ba185d4c38fe0b0f05399ba7b97435a0b054d8726c9915b3a18ea682c14142272a6f1d0c5dd4177eada0e1d0c5534e32d83a18aa69a59c881dbda185f5823cc3f1608cb20d16b6862b7e95a0e6d0c5454124a0b250ebc888342db195a1cf508a313cb4363cb3d9096484fea185a1854dbe6863936b9a1855d8771d434199a18f4d82e9bd3430c190ff4854a393430c010e6885be46ce61640e8d0c556c2fb61da722156868639724807055c6068639363dbd054d87f244ce59ea18f0cada84109a154d0f0b921fbed4363fb2a936da87d5425edeeb50c5f944a9996a186008726c15767c4b0b9c82ff43b322953056c66a8647e2411ef550c78343a4a8aa0e550c5c943ded8aa18f0b8245c3f6eaca0e950c2a9410221548f150c50f53942167d0eec87be4ec2e1f953d63672862f860b990e3c6b287ba821ff90402856542cbe0c010a1ebc284163217190ec782e3c2e9e1dbd043e82a3d114209a1672062287108229f6f850c50f414a61ebf75908230c29861cc3056182f4c3d7a166f1328822bc99b60a9b0e4d8301c56561cb104ad8526c2f761c870e3c82e343b1a1d990e4e856d3d6438fc15c90a4c84134a08b704089047c2fed93219595820442bc2171b0e4d87c6c15361e5b0a1d87fec290e14c70bed8221c3b4ef9211f00a1484825616af214f614863f9e429efc90c767c853db9218a1e8294d2c42799f6d10853dc3b3e09bd0bde8534c15a6096f0e578a7dc15361c9b055d8209c15260c010f919047c2a86b14105528cb7cc295962186008294c3f4a08650e3285b4d7d821eaeed10de0fcf33ef5811f009ae7d6442e6c105e76c886287a0a530428872c597021e5b04ad8556c3ab61f1b0a4d82a6c3d361ddb0b1d826ec28f61f0704e38766c2eb61c3b0bdd853ec390e0abb05fd85835c182ccc10f4e82674393a510b04dc85f4c2a52161558e08766464e275fb0e3c859f438aa0a8d177863f0613420a9343e06df0616e616f30bb987bcc3bd6166b1f8f61f062f7e143d0529add05a3820bcf0f5782144f07e799f7ac0b2e0439621e5b04ad8556c3e36149b054d8776c13761f0704e3870ec2f761c87055d826e42c1ae0c10f4e82674393a510b0be9854a42c2ab1c13afd8766464e21c5514066c706bfbed0c0e8e0c300414a6e6c10fd28219438ca16d35f60c20bc10a21cb10f2d8256c3e36149b0b8d851ec124e17bb7ea079b0672be783f198f8a7dc15361c9b05cd87d6c15761dc711e59103c3cb6095b0f8d8526c3bb6163b04dd851ec3e0e1c3b0bdd8721c2c1a092f6660c294c10a2e0c10f4e82674393a510b0be9854a4142a0ad10574b430473621d990e2a87924294a16790578887f3a183523f158182873c1830c010529856342fba0b8d0fe185f4c2aba15290bb285ea43b820c2d73806dd0628aa16550f39a1d0410a2bb410e5861d06179e082f162f6ed0618020a530f2d8256c3e36149b0b8d851ec124e09a70bdd8f80438ca1eaf0417bf506fbf675fb1f05775063d7e091f5920821cc2aaa0b550f39855cd828209a10a8fbc505f282165f5ca07e5063b7eb640dca0c269c2f4e3cf50f8d8566c3cb6083b23cf7c5062d9e4716d8a0c294c111e170f0be97850616ee14f71f00705062f6efe40c0a0c7dc42f51fe418a8f8597d5c8216cf672091c5b5c838e416720c2044853d8e418edfb19056c8317bf1f0075906180217493064a990639420c38e320c269c2f4e3cf52a0787c6c2b362f750f2d82b6c10764f070b076c907e70209a175c0b3104116e0b8f040f82c1414e635f111f885fdc154af980e620e910415be15df356f8df44160a2b510e58691063b7e0c010a1ea0104163217190ee7876f410fa71974420c2a6c157608270f9182c14525a08b90b528550b008317bf34b39c65cfbe60a9b055d82c141802405f2207b2e04133a0b911be885904296208a13b6f829cc4ab2d1810b077ae06e97ea600d5c0c5d9410f1cb818e588cbd480bdf3818549829cd8b02151f61c08597d7b01c381ba5f85c3c160a9a80dec0c793c160a429f7ac0820f4393a17b752c07d606298e16c70f8d87a6c3ab6503ed2c0d2e7c2c1dc5818b448547dd301f981a8ed827ec3bf672c705fd7a6063b7e0b055d408597d4d02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17757e5865ac76c62ecb0f358c5c94823da6b184d0a92c42cbea2b1187882dcc3ee616f327908b3842ee608f30f79877ac3ed6166b3ae568ac7c962ecb11496bf2c739620a0f0f269119b3963ab1125277b2c6289e0c0f221a98324fef6176f0bef8589491dde4b1f7188c5834963724f1541712c732c2d8510b4482efd62a2165f0f27a02c35163144f2ceb85844f56df0b18e2f85845a1631e4d224b642c613e21de304ec87b1416dd80b1c918856fcd7d2f1310bdbad4c52e62a7310fab82a943c9a16114a9865cc6183e16114c9869cc73662ab10e398c200416e6080b0a45ad3843d019b31af35a8cc43b2a20cd060d8786c2ee61ef3060585a2cc14da3318e29a44444a1a148b0b459812c2ee61ef30a758786c6b7d8d31855285845b261b53184d082a95ca6195319a8eb64c3ca63ab110f06ad345b261853185109785bf263178b0fa58bd4bb2636f5b27d5664c6183e0aa50fe7854148c2e4faaf898c535c1002ce3105d0829842f6e1e810a79873cc2c36091f1066bb8c6d1425a912cc8738c62f6e091f7518ad8c7b22267cb3bb5aef444a1ae03176e885dcc3c5664210435a20c3d4631d9510668306c2c3617730e79853cdc0619231cca8b87441342d5d17618858443eae55df7de88235bd863c0310b4a87a550062c43146e889fcd222269670b088777b8863d911701885dcc10d68dd133e5bb7443c5664214418c73cc15d61fa33d10964841579e0318605828addba1c031f7e8a00c64fe6161134b3826dca24e1db6f7e8e374414e60aa566e8a15444fe61c9b15f582a6cb416161121b785f7bf7a3696713f96ef461002148b0e4582a2c2d1617730479873cc3de60a2b0a75830ac38d61e1b0b7a8f3b42f4608030a90829d3dba31ef5462885bd39ba3cd6113f9637464fe6161134b3ae043aba31c5305a185d0c2ea61d7704ebb63443b461c3f0a7587bac8f4e17730f7987cfc16e6148b0485afb83c3a30aa55268beb44153eaed10f06ae044839641273f656bb462c3e7197054d87b6c3e9208710e92829cce3d1a6d18e4e9962c47b6083cfd68f5345b5a1bad18a8287cbbb5a3143d7a689702d99a21ddf3ef99c65c70420a9b196e96f9c3db60b3b055385af43e9208535b288784cdf165a66e668c783472da6f5afa68d3ead69a315050497753462eead8d10e92bbd4349a3171b18be8fe943e3608e9241a7634638a60b430ba1875dc13ae1da30a7582bac3dd632d30bb9873cc3de60a610a45878ac12166c910f7a7bd462f6e143d52a8bcd44b63e08d73ef99c65c70420a9b196e96f9c3db60b3b0553943143e92b6510429851147fa1f351a5cd8d2c546a26f5b0f0282ebb46a37df338cb82a6c3db60b3b055d82a9c3e92b6512d338776c10761f1b0acd8531c2f4e225ed2a8d3eadf2a28551853992e03f2a3518b12c1829cc2f2599518ffc89ec4154ae7e16bd082a6d42a1b1518426b038415361c9b40a8685464fe66b0527d56054629ae0a4d57286f9463bca145d05b46794610be16115eb06b946154a165f0f27ba943eca30a5165286d9461802143d21a58541470425be7042985af4150614b90ae082963d4a3f25125f982f7b94a3099d0bb285ea3e4a30bdf5928dfc5c7d99d2518ef582fac2fd617730479873cc16e6148b0eb58582c15d660a71f30731463ee2502cc628c20043c62e1e10b18751462c160a8b05b5823ac15d633a130538770c944dd8518e29afc44144a1e557bc882d4c11ee1dd777c887c3b20a30b730a7989c742ee61cf30ef88742c1516225510907be4614e61793398f98edc3bd5f7918400a8e44180a0a0504ca856543a2a15570fcb8515c13ae1f2504abadf0441ae9aa1208fa218418420a2164b085e4b4723a6910426b038415361c9b0e838771c2c1e08010464856fd332216b10f5887724186e0ab70fcba8044136e1c4d2233876db332381910aab85d5c14ae0a730f928255c6be25a1f4d508235c88ce1f56c0c8c7134149ae69104d08c3c57ac214f30e798586d9dc2b6918ec78307c88ce161ef348c247db2c1a6918e29aca44168617430ebb8275c161e1da37b8882fa429d6331959086ca4779221f370aab82fdc17d2c291cc088572cc76e8210de48ec245b1221757052b8515c14e635f110048e0243e4a095779889687d354209a1046bbc2443eadd8918b0782fa5f2c2851118788e0b44199f0918f26986db61230801046485ac43d621f970beb9f42dfe230be960086fc479022084d458885eddee22091f05dfa1c43ee231c5305a185d0c13ae0b0f050295cfc61e187118a6b828142c1e30f10ab0979ad56237a3905ef72c46b1860800c588dafa57a21f31184008232453e20a490e2485fc43be21e810a388a5137a2317b7768882efd7221ed118e2982d0c2e8609d705878768c17d214eb0bb982dcc2e4ab210c288c833445528760dc88de27dec21d91185b985bcc2ee61ef30515853ac2cd64478d888c513c3c9a0a4ec888c714cbcd6ce110bb98302c29d660a70fd185a2cc09615c31f247384629160c1b73b07d84629ae160f05f4bc8443c9a091f43b085dcc16e6148b04358306d642220cd19b0b5d8417bdf211848fb504364230aeb0f75873cc3de6170b0485bd043042315cb0ee582f2c2ee61cf3057982dcc2e161e0b7a08c7125e0220a48ea08e1d842ee60b730a458306c419ae761049f6e046183e57270b0f6604611921c530ed2882f39023f561048fb8043e02308010f18858c42e823d34f008c5edd0021a01185269889b8023172516136004757c20a950b928515c3e1e080f7bf08303c149a5c90fbf0f7b856fc3e7e16bf0c2a6c3936f9e0f3f0c77ec158e2b110feebef8614a654a711a885ecc7de5ebe18a82852bb57c30bbf0e29a4784168617430e6f8275c161e0a0505f4ae785bbc2f5e10e1f77786149a1da305758cb4c39e63bb91ae97d7870f420a7317ba9682c14de0a9b0f02b5e85f3c377a731536e786134230f10ab082dcc387e177330db853ac3e7e1c4d0ed1647873dc2160ef0f0c2304ab35a1e18e269401c4012) (ReplayFast.packedGroup 6 0x17d36364daa2c3b4d86c9dba487a0d359217837ea466b26122e1dbf0b2f85e0d9e92d2c9258b820fba593a749060b8287c3f3e09b70b1f870fc183e084f752487d5c154a69e70435871ac2ee61cf3060582a2c4a1ad8c955888ac453492fa48ec64c26844fe65f570b8d8226c3936256d0ed787c6c29360a9b0b17850ec298e1c7b0a9385f6c2b76be893ead82f739e93144f5888858448ecdb7498f0b87afc122e151f45a469d263c9a083d0a6382b1c3e360a9b0b8d8271c3a0e4bf3233362d261802143d6324bd925fa928d490b6a87b55e162085efea4c50f414a6166304b1878fceace1e4d534463527ca92d5490ae7b1523aa93c5497724858fbca9309197f248213b8a930c010a1eab924186e1d8f0fc7876042f02087d0a27ac444166a2b11054d8781d51620a5705bab3983fc931e4d23d38ac441536705ef724d1e9de121ae49855282f7c3c9acba0fb24c50f414a608c30e61828fc3c9a5adee324c76fc2c9eda48fd24da59c4fe6387ced24c297dc4919a49854da9b43d493154d61d0bf1241536405f0f6d879554da21f48f124c5efcf12687f0e124c2db438ed824985b685c7bf893154d25659fd1410799c49e4c4b8e243bb60bdb0bed820ec3e36149b054d8566c170e14c70bbd8511c294e1c9b0f3d85e9c107a0bdd0426855343c9a1e5d602482a942cbe6e12e024c9fcc1802143d0529823542daa1ed50aea85f9c156e178f0e6f82b7c13be15df0fde85d5c10be1e2d0b1685f4c140a09490b24873c416c60a6d0f828224ca1b63152f1c4c3004287ae9890f8d85c6c108e99890b6a87b542baad98942c4878b42f0e1f870a4d82a6c398e0a3b40c4616262c921f7115ba851b3b3130aa52468666264fe6e688f4c4c50ec298e8188e4c4c2b6c2db61edb0f8d8526c15361ddb0e1d82b1d0313be8915ba82f737d131f717b2877a2653ea0bdccf44c294c11a60a9d2d53825742a5208e540a075a2639daada0cb44d5344dc25e68985529b84b4d136cdf0bc371a263cb614c710207ea262e361c9b0f8d82a6c3cb617db0a58a3dc43961f2898b8d8db84e06dd289860085c6c3bb67e0ad144c781428ddc2899e868c67b05131fff0a1f851fc3dda157ece44c50f43e46ddb0d644e6cc4bcd63160c644c73b428adf4898e29821ac28d61c6b0bb9823cc39e615cb05658586c5b0232f305627a226149af0890552873b42c1df0898e768535c71be610b0b07782261516250d6a2870227dfe2aff133c67fc262fb615bb053d877ec128e0ac70e9394db42a51f7098fee87a744f19d7098aa68b17b2e1317890ec2877c42cca2120c384c5dd5b611fb09842685edd4e61db098549bf4243ff20a053b93af423161315551f008db34b705d3098e2987ccc3cba1f5305ee8570c7665fd09f084a74237a13cd090b449293b3a13cd090b44ad344949dcd09c28482a6c2fb60ac70ed38f804b4161fdd39b3919cb0a130c010a1e8726c3a0e1dc77fd09d3dc101a0c0d2339822d4296a7fa6c884cc3c5a4a1e109842687935c412b4d105df856fcee4e7a390bdb8247d36629ff11878ad8271a62160eeb04d1d2c15719609855d8771c5a16ffa123a5618262fb61dfb05638769c3eaa22f30532854a4172a1fa904ae82f943e665aa6f104c555416aa3e0104d38569c3b4e0ba70bd387c6c29360a9b0f4d8566c15b614bb0f9d8726c3b8e083b0adfa8024177e093f4ff89dc9c2f6ea7317fd08c3c543421cb90b07b802732e21f48d004c50f43f9e2d0b7fd0bf9c37fe31cd757f88515b3fe3091f2f357bfc62aaa424ad7f8c55547c0209a70ed385e9c3e360a9b0acd9249b4fe31c9b3913a93430fe3c4b10439851542caa155505aa8f8043ae61e730ab98269c2b4e1da70bd387c6c29360a9b0acd82b6c29760bbb04838309c3e761c7b0bbd8726c3b8e083b53b8821355ee20bd1050282934389aa0f15eb085edc2b7e1e4f0e9282efd9de2091f1af88e4f461e2b251060785d24886a60c93fbd827c5b5e1cef1851cada4453e235f17c7885a242e92443530649fdec13e278ef6d78c714ca6d2176f0bef85e4c40120a1315ed877ac17d617eb128685dcc11e61cf30b178212c3996098b0fc58232c3b965aef0fa987b94d0b21ec50b328596471fa96a0fc78c50f564a20c0f256f82fa5e6221c495cd085dbc13e209d906128e32c2e71a0f184d0afdc43c9e77a705ef6fdc6156e17ef4f28b9ac4101daf71f438bfec5eee18f718b5489cfbeee3d77115958535baee37f670a6bb8e8417bda7718e29ba5c428c61d5305a9823dc2b9e09df0b1e874f43ca609530f49877ac2fd617730e7982dcc2916176b0b0582bad1ae21dd771d0ace842c7d8d71850289434a346d2510b1f8268461e21f0f42b8ffe85f2e31f4950d0872e532e33f416b207a5c62f6ede70d4b8c5c9417d257a77138b80c45b7217a30fd185dccfc4e086b23c07f9c63b320b993296779c638a6fc7105a185d0c2ea60acf0e6f8268c29d60aeb0bb9873cc16e6148b0bf5b09c417a20a051286b6344387ee271058792fcc886a60c93571789c62e4a30f15908709c613aee3a17bd07f1c790e208050502ba1c508e28c7156d08535b18e31daf0a2787d5c2c5e2b2b198f9549c2a9a63fac238c5dd530e20a573d0f8a4b330e377a776d87a1c6180290710a1e721c61802143d62d8b56c500e290718b6a87b542eaee3a16f30601c73f62ffb1852bb8e84f43e4716cfd8f9ec4134277a74bd8ab685af6227f30a2b75ec62e4ae5a0cbd8cacac3eade7b1e5d885a24886a7f7b4dd8b8e855762ecb0cdd8c735c3a4a48eed5d8c7534d1ddcbb1c9d88515dc7420c0f0ea69fd9b276317251af8af6c447e2710b2ab09fd437b639db105ef776c62a060b22ced8ddc9cfecdedb1bfb3ab6c63a9a2d0b7fd0872e4900e1e56ead8c763c2fde155771d0bbe838b6391b10ec785fbd53620bf705f485c958521a9b193f987d24886a7f7b0e92821c4bbf991b1d358a6cc59d62165f7358ad8c54e62eeb1545887bdbdd6377a713f98303b9d63165f73588a4b52d62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44357cd08ef7c153617db0efd85a1c128e0ac72295bfc24eab6171b0e9488bcc852a1f5d0f8d90da415b66630c34cc5e0cfc8687f0dd4cc5e0d0fe21ced04768735c3c1e08114f8c7ca67ea3209f6d94cfd464295dd299856882ba32533f5190b1778a6616e61f730a7985dcc11e61cf30e8587d2c15960a8b168ea5c2319331d050b3c7d266136e0a4d6cd4823b410ede49993f98726c57d60a9b0ed38f804b416678ccc4cc300414a61db105d8856dc3e92387d1906ada8415b608ed05b687c6c28ee0a7704d3afe833e339d296044a1fc35e33db0943f873c6610021e8104c8824841061d71984c8820c32e3309c70ee382f1c3e360a9b0acd8796c2fb6099b11597ac6610020be92bd99fd2c1491f319850282fa5e821d319e18c87d24b1b69e6933ad70c6615b6ec1904ed7f4663c32b3a0de8cc20245df9dd19c384a1fc33a3317836b447b46614e617836c889577d52e1f519ff38850f36a33a519178f979ac61e29110d28cc21ac38d6166b0bb9873cc3de60c0b054585bcd7c31c9198b8a872543d2a20cd17ae8586c3c361cf30f79853cc2d16be1998789829bbc3308c90e298284cb5de1f530f729a1642cca17c90b04af94428ba65250ea89d913f4339a190eefaac45bad19a19f848876bd75d20a9b55889c65be4330c010a1e85b543daa175f056f8717da162085efe0cc7835e5d2165f048bbd063d8331f1b0f4d8271c2d769668fa0cc7afc2f5e8ce90497aeba41536165b0bed824ec2b760a7b0efd8251c3e8e0ac70e938769c3b7e81e95b20a8063c033156d5f3468067e7d217bf06008294dbad2bbe9199587d5411a617650edc856e4974e152929b690b4415721f5d0a5d8e14c78c1bbe98bca82854182a644b0a949dea53cd2689cf9f4c232438a60a530bdf8bc7c10d6146b0e35859ac2ee608f30e7987bcc29d6144b05658586c2de660a768f487394142a0c153da585f4c2a521fd30e9487d4c2f921fe331c5b2c447eba1ec4e8f4c714c6656fee90f998288c9e9581e9a08b82a2bfdd30c010efc827e43eaa4d4d0aa8822842eca17690a74828c42e920bdd0a4882b6cc8da42d11e306eba64dbe0c00ed74c5c6c13361f1b0acd852ec178e9668f974c7c8c3b5e0a3f041f8217c142e1e3f7cd082a6c2d0e1da71f0085d35cfc1ace99a56bd3a519d34f1706057d3a65e3e57172fab821ac28d61c6b0535859ac2ee608f30e7982bcc3de6178b0fa58572c165614eb0ef58552c3c961d2b0b0d85d2c2de616b94eb4b0da52ed276d7051f820fc10be0a170f1fb2da32ed308c90e29b65a4141a09e50af285f243ea616910ae185c741119cb699886aac454fe27197054d87b6c1576287f20db70da63cda081d0af6af9a43fbddd69bfb3adf833ad308c90e2985ae42c5e081d3b6bb65a413ca15e50be487d4c2d2215c30518825e41745d969840082324172aa1690ba882d442f920a0d0f40872a4168240d0d0b4c2004146234810548a14c37cd31c53174f9c39b3cd353254b34852ec2d761f1b0f4d85c6c13b678b0cb34c50f4f7ca37b7055c719a67e82a640c334d599414e617833742769a6177eea68cd34c75d428d9ea69d5e487afdb35295a90eb9bb1a50fe21e053f3592d14b71617490fa482afcba62096d0b5f7b1a63d06084305c18560c415a85a90435851ac38d6166b0bb9823cc39e61ef30bf98302c2f161f4b0e55876ac29d61f6b05458586c2de6250d10668c5843c6216310aa88714c14a61e0536cf9f9ace60a5b8b25a29c944153617490fa48251c3e8e0ac70ed3821c57b5208ef2bf3858942fa671b10f99944942a461f530f2082e8c18662f52ded4c3004fc4a153f3318bfc242c821d2938d8826443fa6296ccad4c5e0d0fe2c0890f0293eab0b53443529929e92c8595d9a98f0ba66a62a3e1dbf7894abfc50652f6a90f529e29dc35191a985b9b8223c353695b39939429c15361dfb04a38769dea526e137ee49636c160acd28fb54f9aa42f060aa55d6893eabcd53bd2905529e29d1552e2a90bc1900ad0fe20a550f02b72a504918aa9dfe485e0c80560a550f02b72a3c553178327d5829543c0adca97ee4b1f23b95344352992a5a24a9a20adb0b6d87b6c3e36149b054d85e6c38b61ddb0e1d8201c2f0e1727043385a1cb416a7c90600850f414a61c9d05ee825743cba15290ae885f4c3ee25a3512e694a2c3b5a09ad0b20859f43fb21ea0eb94d10d4a64a96892b6985b6c3db609db0b4e87dc4a05a22f30a4d82a6c3d3615910bc891ac43a760807043385aec8d2983298a6787b3d5a51bd298bc1a74a3ba531c9d7524674a6154a0b0527d56b4a74a529828e694dcc9dcf9250a6fa94c2b6c2bb61f1b0acd8271d5251a5298bc1b24a43d4a44352992a5a242bb6159b5494c7a9cd4d5c92985528f5b48055f129fc14a44a58d923e00c894c2a959c529e28d094d2b2d0452089b0e4d8afac3cba9428cf14c9fcc1022e7c90e4d738a6393a27f30b8d8726c3e360a9b0a6382f7412ba1e5d052985f6c14761da739d3854a42fa61f714f44872344fe6171b0f8d82b6c170e708ac114c294c9596171b0e4d8afac3e360a9b0e98850ec2fb61da74f4485f4b2853149b054d854c43c762d616be47e0a7405214cf0f67a60a63a9e0a730bc182db4abbe1c4f7ee482d543ce6157376e4680a7005282497de4600a7bf929fc95fe4d844df791dfc9bf09bef233f93f7c9043982d543ce615736ae47df27fb92081163e475f262fb60ac76f4479f261536a7c98f919056b8f93bbc96b64874fbf793178343f86ef262f06512761248840d5793ac891056821ac38d6166b0bb9873cc3de60c0b054585bcdbb91fdc98f06872750d91ddc998b0afb833b939ea10aeb7b72614a6f5c96ae48563dcd91f5c9852987fbdcd91d5c9f2e48547d5fe1e5c9852982685bd9209a50e32822dc3d3e0b9f0f8f85e0c16dab1c94f508755b639334b1137f9ddac3d5e156f0aa8b5a844fe63e5f0e3d77b274d920a52cf64c23542fce178f040f85d7c15be1d5f6b64c5e0c16da87f0f364ebfc54d93) (ReplayFast.packedGroup 6 0x16cf108872be7b352dcf8c57cc735c14ae99a8d97cc293545f21e6d5dbc890c345f31e4f0edfa1fc559f2c0897444773e775329cf9853f823b53b91acf98edfa1fc569f2081110816d3e657d64acb0a6b653e6109a1e170bdf876fc123e1e4f647c6e3e62d760a9b0f4d85f6c13b648d0e47cc597d0ef188f98e298294c2e9248d104f885f6c10760a9b0acd9852c2f4e16590be987b143fa632f2e7bcc20ec91a18f7984fda5de43bf5b7798a6382b1d2ef31f1b054d8776c3db648d0c3bcef5e43cda5a6addbcc2f453d41db799f00b0224bd961da6d5bccb4fc5c1620bf0a947cde72af21e930ef585fac43a617730e79829852351fd798f36bd2637af399a9434c775e63e7a08bd0e1fa19a42f06d8d10f36873b533520b0ecabcc79b439da4f656cd487c3b0af31ced23537e5e74cf215650accaa9e43eaa1fe56f3c8acac2e361c9b0f8d82a6c177617db0add854a41372179155c0779e615722dcb0a5d872ec2a521f1b0a4d85e44137617bb04dcaae034cf309fb0efd87c6c1536171b04e382aec5656d608d53cc5f945e55ca79aef2877ac66329108d93ce09e43eaa8b390ff2854a42b3ac078c13cc294c3aca0b650a948dc45d8f31d4d7e8c82844296214d10e5885f743bda09ed3236bcee54772168d044d8266c3e36149b0acd852ec120e160705e3bfe842fea1cb90bec82dd380f31d4d7e8c85f7413da689cefdcfbee5fe219fb990ec8bc7bdf732f1f10ec821239f731ebf149063ee62b961dcb0bb9873cc16e6170b53dccc3c5d631c7b98acd82f1dff41fbb98f02a8683777338090fb68802337731f6d187895eccc8beaf611af67cee62ab617db0600852c4b8ee734cd1dcc52c4807e734cc1dcc547ddb71fdb98606820342e6a5be4cedcc7a0dba31edb9e6dc87554fb6dcdb9fadc92c5cc36df5b985aa9f6db6b73147b0e3d87c6c29360bdb6344716e629da2f1f0435859ac2ee61ef30e8585bcc61e20a490f38a9383637343b30b35746e62e364a510ba487d25e5120b557d447fae63bba17550aee77ae6298e1f1b0b8d9de9b5d730a5f535c82464146e158f0bc7a5ae7c572dcb930db69ae62cbefab8e35cc28442ead86b98b0885f5bf573151f6d5c6eae63edaf960ed5cc793d25721fb7695c6aae6100208c9266f82924893e1c48e95cc785d797192b98fdbb8ae6b2ce17552ba7a0ae615361c9b3bd36f2e75e32dcb98eaa926db39730a5305638769dee122b10c65cface42fb5f4b98b0c8583b69731e6d040e8d7c54f32088f0bb3a12e63cda081d1af8aa2e42acea7990feb6a2e71172cb3905b3622e74f3217f7040787bdd2e72c33904aa8a4843bb617db0fed87c6c15361e9b0a5d8726c3b8e77a77fd0bca64157197398eaa8785d0e723d6d7cb061ce62c9ebf591cb6a1fc4103adee0f59cc2a6cb705ab398aaa8835b96731e17599c62ce614a644f14bcc6cce62c9ef960e99ccf8055fe21da716ac92fcb8673be391af8afd65fc7287f16144a44e42f2620090ef582fac2fd61feb128685dcc11e61cf305798562c10d60c1b04c587e2c11961dcb052582a94cf9ade195e30644e78272081d0af687f7b82730c0f04f68243bfc730aa50feb6f8e63f6e08010e298593d0fe235f175acafd64181e15ed1e8687f7ca30620090bc9894343bd60beb0bf587fac2ee608f30e7982bcc1016158b04258592c12961d4b0e6585aac2f56086b0ab585dac18361d1b04f987fcc13161f8b046587f2c15560bab0f35875ac2a36160b0ee58292c2d72fc5945ec87a05807216530bf1a296599b20abce01cc232438a61f5367ec85f2412ca0b1d0e489f85b9fb3abd90e29baf64157a08135dec8568c18660b950b728bb5c8345bbd984018935c75aed798f5ecc70f47ab9abd984f28799417298bd984008232438a60a0140ec87d4d4bb214c90ea88282458e61c4d696c828842c42f5d904f28d203ebb395d904098f574157995d98f568799475ada5d9846485f2412ca0b1d2975858cc3d860abd049a8204c10ea1ecd48ec8d184c86d91d984008728c601a1d2104816076611921c530b29b786514b28ad9055ea9b64389aa2d94b6cbcb642f9196d98ea8828257ca1a6d984008714c2f461fa361709fabc70560ab3321b830846ed58ad985a88addbe5b32ed70b3285613a5b308c90a6487545ae31a2d98e2987ffc2afa1d7d0ad185acc172a1e850b328d9b399b30801046487ffc3d02f7590b1a82b65beb22ed7706c8713551b21d410a609267d8e61a8d985be8728da1b2c7310ef2b4e63a1b308010aa08d1cbc1b308010fd19fabc2afa15413ba06fd66149a8550efacc7b9449e61ec505ca82a14390a5f40fbacccec45782092315bb8303c2b4617d10ba887f447a1a157d04beb6963d6b3177504008714d0fe235f1040e827b4101e09f718cf8243ca30620090bc9894343bd60beb0bf587fac2ee608f30e7982bcc1016158b04258592c12961d4b0b55821ac183609f30ff98262c3f1608cb0555875ac2c161dcb052585ae5f0b21f330b29bf16514b20abd752c8af04124615e515bb8568c441a17d10ba887f442afa097d0f40b6966728a157105607a9662bee92596f0c877db14b31c3d10d499704389a1dc2c92cc5f952f320a9b0ed38f8046655fc5984008e4f4df62784b1e0e854e543c280e1422c828059c020921678c875f4fe420830c22ce61641001f8598e2987d4c3fa6a858cc2cc7a04583ac730d42cc28e5e0b25aef0efb7c16611920a530aa2a5e645dae0a9b0bed877ec3b4e3e010be9820543eaa0a650bb2854a43b0a1fa9256875e6659ae1eaccbccc726cef4e9608d3cccc3c5b2c1c799852985c6c39361f1b054d827ec3b4e3e01153972e67c7421756c5ccf8e843f2df3999a6f8200367330a210b6c74e6628ba1eb2c9ccc3005cfc2a7f1054d87b6c11760abb0ee3be684836e1f490e5cb58258cd1f599860fbf4642aadd5998400858043a021f6111f0716663cf21d257e0cbe8637333899920b58735d19129e290e4ea712313334fab0b077c66639362b2b5d74746661022)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b0a258552c3c961d2b0b0d85bcc2d7297690a8a87c559b42a16910bc8228c2ea216330b8e85f23ab4b0a730f0bba695f34a8524e2d2ff4644f6185a5fe8c8775bf34b0c010a1e85b543daadd24f4d2c281417d2a1a5046a82adc2fde1cdf04efbb495e431a1a5f5528297dba321e8331b3856fc177eeea5978f821ac38d6166b0bb9873cc3de60c0b054585bcc2f6eed25187882ebdbad2084d2fab7aa9617de0a9f0acfb7293154b1e797a528579c17de17ef054f8567d794af5990502b7293794be12505fb772962e4a0be96e8ca60445e3e3b310ae57d296100208c9559282a042d621eb104d885724156e1d77047b82c05224a0a730beba94942e4add197e8c87a0c13062f1f0fcbbe68410d6146b050282fa4153617730479b7ee42b96144b05658272c29da1f6d0b4982b6410ee1c773d2882cdc2fca8608d592c3004287af525046a85b543daa17e70e6f8277de4320a734692bb495ba4b17573ba58a933da4b0a050e2682fa56a318d25e0928203bea4b15bf489282efc3c2ec5250b07694963f06af18e292fe4950a4b77276eb47e496140a0be9649282134389a83b9049f7249614bef124c492c78350771f125eeb49e8e59232b518c892c5a25c24b4fab0f41b3093824bf6250f9e82b3c39be0bff054993eada58a1e836612870fbec4bbfc50bdf8793c2cbe0a9327d587a0db44ac2250426a4e63b44b08010b40b4b14109e63677cd082a6c2fb61dfb04a382b1d304a148ee112eb0949d4e4ae70fcfbe684125e1e0d46126b097d04acc25b1b3b9093184b0a9b0bed877ec128e0ac74c1279097f3420a9b0bed877ec128e0ac70497a6097b5d2d318f412c785c1472d2c50fab826dc140a0a73178f824bc38d6c5990e7982a2c4a19bfc58b2785efd2f8a08d50fc7a0e84ed4e145f0fcf85134fb4d97c5fde28239c2fce76a743e2f4b14182dfbc58f27b2f15578a76a76962abe83578bd2c5790c72f163c1a165f3b53b64c43d06f9a1054d8556c2fb6093b0add87eec14f61dfb0fa382b1c2c4e1d270ed3a8715fe121d2504978bc7cceb6b4c50bb285e4410d663790e72940b488d217735f62821c429321f4b0a4a85e13438b40276b94824bd3e8ab4c4df62f64c4ed4e1e837cd0a4e641536155b0bed824ec2b760a7b0efd87d1c3a4ed2c504db858bd698a0a15060a8760da342548b05ae95345a331d2c58bbabbd13258b774b1ed778b1688d28c99054d85eec1576149b0b9c8256c2bf60b310b7c87d53198b3e0139cfb2813698b1f550bb2854a415a2ff450598876441772d28913a682ae3318b1cb11339856a556f1c8c58a2a8f8043ce6c7990ed38acad0b41e0c58eca89434505a36ecc062c549489b5ff45aeadb4a637e8b1f2f0a5782af33e8b0c152bbe7bd1615260a730bc18593c38a61fff68a28218c28c61d5305a98565c172e08f70e7b8573c173e09df057f85ffc2c7a1d3d0f298254c2bfef5450f87858659a8a1dd771d0879b4c226d24527b273516140a0a4d79bc7d5162e4a1ced1b8c97794f67e1deb0bf58206d0fe217730e7987bcc3c320b730b058222c3bae0a4d798c7451638a61fff41228750c2ea60a970f4b875dc2eee0acf0f4f8737c29fe0bff0a9e8554c3dfeda45058785c9439da84453c5f8281413adda458b4485865c48a0bd171d0879b4acca7e136922f6de542529f18f122c275c140a0a4d6ebc60917388a1fff04df87afdd0899c458b4485c9439da84450a6b82814149a0be90ab08785c9a16271f768c6111617a29d18fc22ca7c414921c490f388e273d08b0bdf7a5c8547d700a1ff90402828143a2a0895054abfe142f7edb84ffc2c50f414a6147d0e3e8230c29860ac304cb87ddc3d7a0bbd0b878575d3b929cf90408879b4154a70c6edc2c3004287a0a53524287b542baa08170f5b85fbc2b7a1fbd0407b2e642b5e0a2f0bab879b411da0aa50408a7b248c8e095f47bcadde5e90ae6850e4e82a742d3a1c5f0be9828543cbace8568c2923442a520ad105848882ba30b1ddb05ed85f6c3e36149b054d82b6c288e614b20db821b42cb290b0e742c732c1596177304798246c1436d308f342c294c3e460bdd0f2e825742fa61f650faa85f9416de8c850a948776c3e360adb0a5d87f1c3e921543043882ae4293217850fa585dcc39960c1b447c632162f22cc50fa42c269c2f4e1f1b0acd82b6d9ef1a485c202b4215610af0854442b22153d42db790408a74a3910b1e677a826221616cef504f842c7845ea09b0858473bd413a10b0c010ed882ec43f62158105c087f5c10ae1d37049bb4a853d42e805055282b6c2db61edb05b6823b42a9a1f1b0a4d82a6c14ee147705038211c134e1c67040385e1c10ce1dfb1f00af4142f2a332b0f2e9f24d34d1bd05852987d54142a17d3054e94a54136a1e2cfa82c3004287ad1050b8c8539c3b7a087d0f7b8295d0fe20aa5040882db411da292d30a582d3d71f2154ee882c3004287aba050b8887c441122176704b387b9c15ce0aa5040882cc43cb6095b0aad87c6c29360a9b0a3d8271c2f760abb3b636e8170fe208ed6602905ad3e32160ee502c51542caa15731f008269c2b4e1da76b8487c6c29360a9b0a5d82eec184e1c7b0e4dbda83980b14570b2b8840c154ae4055ff893eabc80b27f30e4d9c89d733184058f36aede429adb8058b078245c3f6ec804f402c2a9410229898e402e53e42f7e1e17700282adc2fded9f8f002f6fe43e6e1d8f0b4fbdfe4149a144d0aab8587d3d421e6d5cfc95d93eff3f5f90aaba9fe50fe2d9a92bb269fe63cda17ed0af68747c7506171eedfcc20041192d9f90b58856c4186e0b770f00a57e5ebf21f977ebca1fc42fda15ed043b87494ef069a011adc952fcff227f50fafcc2f453d421e6d657c657e6149a73ef0fcba2e643cdadcf95cfcf6de5ba51d9f98b2facbe4b9221e6d0476a1be417a2abc91656afbe5b3522e03053f82a95c932da68df7cc3004287a1f23058c85c642d9e1dbd043e8293c151e0aa538cb87814153669bac37cc3004287a0aa5457cb2be42e32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2550ed766f563eaeb9e5040882c15a372328d23e76cf577baa1e550aaab079547abddd56e8cb3b943d06bde4deeaefd5533a9ddd58e2982894154abc616e8c8783d9a122f1f0435871ac2ee61cf30ef58246c2c3615936e308cbcb33abb4d15bf07a7562eae1e196f30727579eaab4d55e6abeb542a3efd195b6a87554524217db0fed82a6c3d361c9b0ee39de9dff422d0b7a8c8595b6dab96d51a8ea14932dab77a70e4d82a6c3b4e3e014cf27eb56144a1e5504aa8547d47ca09d756ca82684ef4e171b0e4d87c6c153609fb0a638769cee4eaa94de6ac294c2c3a1e1d0b6b878643a9a9b15502a8777369ab0be96c6a853fd89aa1c4d6f3271356167e1e4d41dcb7ae5e129d8d585398547d21aab0d50f9f879352d71f0d584aaa7d5361ab1c4d622a8dbb321abed256f3282135feaa095557aa7fd573eaaaf54dfaacf805e3ca7f66cfaac7555afc29094d7aad3b5c127dcf558e298518c14c61d5305cf82bfc2c7a1d3d0f29a2d550b4ab15505f4875549dae14bf0e26be79316ab0a2504aa87c949dae15ef0a5f829cc15caa3e50eeb82fa4389aa555187882dcc3ee617730479877ac159615930ec482b134aabb6e57372a4d8418160a0b0bb9823cc29161ccb0465a5c245a3a80c4d8aae169417d20a73532a8a485adca4ed71f00852fc3b4e0ba70e2685c9594f20a9b0f4d87a0c39361dc73bd3aa9534cab17db0fed82a6c3d361c9b0ee39de9dff42aa55d94c8b42b94ab1725452ac597de4ab0bbf492a6c957adca72277cd06495638a6151f74cab8154168617430a7f829bc3c0a999504eb8281417d20a73542abc2443e7e1c4d05d1b115629d61eeb0bb987bcc16e6148b0485af86350ab09551490a21562fb60a9b0e4d8771dff42b9a0f02ac7afd00a9a0558a63b0156b2a2ffa0c02af565414e69b9504aa8755452421ddb0bed87c6c153614bb0e4d8771d8f2aadb1315371e56c54effa10f26be685da4a0baecdcaf8e55e122dd197692b8c54175e1f6f0f0287c958a49e395a8c5ab655fa32d6e50f2b8f805ba321da70f41a16835b2b1f250539abc6547cae31504ab756563ff20a0562caa8f9429adc59584aa878645242c5a5465c8595b332b1e1951f27a65613420a1178ca72656c8be0a711af67c657c32a0b550f2aa8a25a3c9e195bbd385c6c39361f1b054d827ec298e17db0ed3aaa54109a1e4d35f4856fd9f721ebf1f00b5b943e4a0a73754a8235c3edee31553987aa57da4a14d6d54ae4255e12a3fa515f58ac44d2ce3e016070bef859dca1f254a4a82814132a159504eb8255c15ae1cd723398f4f4523a2f1eca4aee25413ae1d7f0e3f87cfc17d2b1e4dc4ac29cc8ce6b291178fb8c54c8be09710a777c25614a6161d0f0ebfae3212b17552ba778257ae2a171b044db6ba43e36149b0aaa8591c298e17470fee820f416bae7150fce75c56521621914ef279c56287a171b04cd87c6c2b36090705e397e9b362b0a110ea682c15fd7214c7056387c6c1536171b4ef278c5611929c150fc18bc7c13061d830b49821ac28d61c6b0bb9823cc39e61d0b0fa58572c28960acb05458e025ec2af1150ef8856242f92166505ca82d143b09f1158400bf854122a0ac50f6282a1415b20a210bc47f856100208c905ca85b942f921c710bc4a3856840ef930fb0ac2b945e3e1d830b49821ac28d61c6b0bb9823cc39e615cb0aa582c6c15161e4b0b0d82e5411921c5316c0859943ea621790be485ae43d6615690bbc670565e3e086b0e3585dcc39e61d0b0ef582a2c70128415580a823142b258415846482125602a16e5149566056613e1fdf276b874fb902b1d4d0508b231537c9b0158e298bc7c10d61c6b0bb9873cc2b961deb0b0d8b604413e1f52f7f2c2024142637e0e7f2c251c3e8e0ac70ed3852c439623e0155f287f242b5220bf459c6ef9796223f5d1f4f66f9672be315f59f26af962a521fe50a74bb1e43ea9b3e5fcd082a6c2ab617db4c6268f963a9a0b050508a76e55bc9bde5854d8726d3bcb0c014af2850f35bcb0c010a1e8284442820a9b0e4da579615761d070ee3b11838bcb080904b8b0043f3cba51944f26e7962b6ec9e50fab667966a3ad6e4f4f2c58643c321456e4f2c2c15adc989e58a82afd13e3cb82b90ed36c796389a96e4e8f2f879523cbb4d16b7278796524282b90bed707962c22160ec0f2c58443a1dfee5841d96e2c2b3617a732b37bb963ffed2c50a1f73b96ae9e5a0ac772c7a94c94df6e58f328d1db6dcbe299482875b961526aae4cb72c75b5b5c9e6e58f18858c45c420a910b4882d444ac1dae5b8cfa4d854f71eae58b5c89ccb55cbc96504d0a4d94123e0a730b2782efc2b7efce558b270b9610021c8143e27f3962eeaece50502b1ae556c9ece58600850f511ca08d50b6a87b542fce0ab77c72b1ae5da4a161104077e39638be1e4d575cb9f843d060a9b0e83877d311cbf3650f0b820041192af65054085ac43d621f97435cadf842e4a5a8b4fdcbec235ecb8f655588adf831ecbab650e268297d36622f1f0435871ac2cd617730e7987bcc18160a8b0b79afb8356cb77275bf072d963eda589f05247cd963a9a42a716acb9f8326cb0c010a1e8290412320b190b8c8239c186e1d8f0fc782b3c2b9ed2c505398513c14221611052b87bddda4a0a4f5888beae5cfc21e83054d82aec3e71c9658f278593dd8cab165852fa0593a2cb0bd10502829cd6cca8e6540b2f4b1417bdfe658f41a4a641571de65b13b97c5cae2e5f5758dc8bc7b1ccb6d4b42bc87e7b6ccba66536a587fdc9d4e1f9ed332f4b14387e0c1704db858fc183e0c0f742287a0c3f062f1f0497a4e6438d6084d0e79874941516250d62ccab3a43b5ddc65846ab4b1410bdec658bbaa2a95ab4a165f42928281414e6091f0adf82005c0ca1c810acb9472c5e3e1e830fc1821acc6ce17730b0b857cc18161c4d6acc7819614be0bbf051cbc245bad2084d0bdb85ebcbe2e57172ceb89434beaeb6096bd2c232413061d83178f821ac28d61c6b0b3585dcc11e61cf30f798572c1656) (ReplayFast.packedGroup 6 0x9f8ce826c29cc1002af8d0e6a82b54135e155f58c6875bbbf1b0b6743c667e362a4a1ce757c6e5a35c62a64f304ab7de372f32a679054d8556c2fb6cfe4d3c6c796d80aa3bdec3c6c583c103a165f74c6b003416bef18cd5c6c2844b65ee68d44c6a6635c71aa38d5b4678e362c221ff6d1c6c597d4a6ace8d040eb0a2522720a730a2b8749509728d8d978fbd63610d61c6b053585dcc39e60af30bc587d2c3bd6161b0ba5b8063331b16110b877a63612521767040eb0033131b161104477c6362dfece8cd8c6c2b941012bd190b5587aac2ee61ef30e858572c2d96084905ca82a15dfc9ce8d8fff879dd481a08fedb46c7ffd03c9d68d8b08b00332d1b1725634679a362c221fd6d346c597d4a69c68d8539b4b1453e235f11462a0594287a0a536c46829f43cc615630ae9ae58417ae0a110f0c87534160ac00d04f6877b43efe1e7f5ddcb17943bde1f254fd0825bcddbe177b0fbd8526c1536089b7006762362cbe893504f6877b58e1ab4b9056b8755c39aebbb91004aaae58bca09570f928d4752f3228654bcc82a6c3bf61da71f00a7e843cae17e50faa82995e419c70d852982f44160a0a110f0c875354a1a08650a3287194185216d30f8f82c7d7772c5e50ab787c952f320a9b0aad829ec3a4e14b17a86a7e843d5df50d84ec827e439a29c891ba68ab334a1b0a730b928a7c46be20abf10048e025557209a10582a44342aaa3e014f068f87b221bf60d0a52a9ed5941afa0d0e97b17955c1a9e0d8ed3a1ed4174dae0d8be7a5e645e22d60cfb06cf87cddde1792eb06e5e641536155b0efd8251c3e8eb278fd06c55942b322d0b054dac0346ffa3dbce506e5c65ff42c814f906c25c42f261deb05f58206c2ee608f30f798752c1196088b0ec285e1410922ed70bf8a2183e81bd2c50fab6d0362fb60ac7149085f73c81b0a116006690362a1e081d529a6103614220bd6fc06c7ffc13fe1dff047fa0034287da80d8fff8727c133e179f693a6c0361802155b0bed8acfbc01b155b0bed88acb801b17bf4006fd1d4123e1fff65fa852f4397a159705cb823dc39ee0b9f0affb6fd5acea0a9b0ed38f805bb6a8ee54eda76fd63ff20a0562caab1843badcbf58adf829cc3ffea27544ba82014140a0a954afa8725c2aee1c9f0f6b85cbc38ded675054d8556c2fb6e9a140d093e632beb0c01447ab1bd42e221f110448878a43dce0ae704b387cc516121e190f2d8256c2ab61d5b0f8d8526c15361e9b0a3d8271c124e17bb0e8396e0c2d8effa10406830343f2a1c554d7abb9d43fb9c6f5c67ab6bd43c32085762ca76bd63f6eb2f4cd7ac50f413f21d390eec851e415fa167cd97af8bd545eaac610e2b78bd758c20b56d17aeb1843cce1f97046b8595c3caedd69458482a9514aaa3d4c67ac294c296e082906148734c2da61d570f57820bdacea1e19054db82542ab6ffa1294b8a42b11eb1e0d487a82f9c296e83b8c87af7dd43c321e6705ab8715c12ce08576aca77dd61802ad754492876c4146e16b70e9b824dc10ae72df6a3aa2c249fa21fd70f2d8556c3ab61f1b054d87a6c138e1d070b63bfe84107a0c0d48babeae42a3a1dd535398bc7c12e20bcd3122821ab5aeb0c010b8887c4411221ee705738259c9fa21e5b04ad8556c3e36149b054d851ec138e17bb055db8a8312eb09170f0b8a3143f6efe74c8bac50f539720a9b0e838771dfb71fe75c492b49d5e1aa164f5b3a7b9d6287a0a530f9182ecc11060b22db3ac297d2ce9d6758e4db71d32ceb08010464a08d42d621eb10edb9039dadca0a2551f2a34d547aa0aa505f4b3425bf71d275845b8563c3fdea534d13ac7fe42a0a1ce730458523dd8e9dc758e838771d8a69ec758617824dd18e9cc758b92b16e318eb0ae7699a7d1d6109a1fb74a3a751d6154ae934ca3ac7ffd266ab7b50ffc82014140a0a9565dab3ed5c0ea09bed43ac5764b595c875860085d942f224d87366d741d61336c7b96d74781d63a9a09670e2b82d5c3cce1f970eab8275daf6a80550a2b73ed63ffe149f0ea68555b6f6b091f4bda75ed62c328db4cbdaeced5d76a28c4d3dac5f6c3fb687b5854d87a6c3b8e2d0b7fd09cecbd76b1d4d04b3a34d3976b1fff0aff875343badb3b58fffb36d4297a1cbd0acb82e5c11ee0b9f0affb76d7db6a9db5c51a87c3bdb6b161975f0a36d39b6b164f7ada636d6154a95b4fadac245c3c2e0a5f48da656d792ca3e0104d38569c3b4e17a70f8d8526c1536159b056d852ec3e761c9b0ee3820ed0ae191b58fffb0ad43aee1e9f0f7fb83143c9a0a730f9fac35575a20b0f0b0c82a9592ca3e0177f8b4ce4134e15a70ed385e9cd31a1f1b0a4d82a6c2b3687f1056d852ec3e761c9b0ee3820ec3d06f970e15ac200411921fff699a87ac4136208b704bb8793414e6608b579a85f5c17d21725785a825543e4add19059b8bc7c10d6f4890bb9824543e9630b6f85af7cd4524217db0fed82a6c3d361dc71685bfe85ea321e36ef9af74643d06b25577526bcd62d1216190552b2595c28209a70ad38769c174e17a70f8d8526c15361e9b0acd82b6c29761f3b0e4d8771c1076f234e99ae94d451899335848b8547c518a1d730b52a54d43ff241270b27980ac14be608b529a634d638ae0b570f3387e5d4a699535eb72bfb945241a5358f5fa24d38a6bffa14ef2830343caafce10e5a9022bd26b1f49056db0155863189358a8f82f7c3a4aa1350b0caf8d42c1da135cf1aaf8d42c1e0aa548f26f8d62d12c9d5452a678d62aaa0b551f008269c2b4e1da705d385e9c3e36149b054d87a6c2b360adb0a5d87cec39361dc7041dbc8d5146b16896e1a7c8d7ff4277a77ddc872e41572f5197004827db046b9c350b4482f7db86bc9d5652a670d7186a09550b0ca7d54181d8c35e81aabd543bbe0c0f34b39c65c15360abb0ee389fcc1526e8450552a6f55606a0b551f00a6685fcc9b035da68b4593a06b0a390549acf55d08a0c0f055287a0c5e3e086b0e35859ac2ee61cf30f798302c151616f34dea871344a1a60a704d0b5e9472da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec1d380b6587641ae1499750eb6874155e1faf790689cf3b43b97197fd0b2873d43b152f550efc834823dca1d8600850f50342e00d054d82aec3c0e1d07045c877642bb2167d0b20872d47b3dec1d8509aef93583b081d40b273077eb1a3f1f178fbc834fc3dd41de376876fc3ffe881d044b879dc2e9e0b5f0baf823fc2dfe88ad0502beab3103b1e4f0fdb87ffdefda1eff0aff87d7c11be8fed0e87bb5b43dae866d0fffbe0341822143ec7f6c5a253ed9f7edf5f6b9fb416ae0a05445679fb7115a0a050eeb85d5d37dad2c56b4687d5b37dbcaed0a2b7afb618020bd10f0ca0fb428821fe705cbb0fb5a58abb2d050b70fb795da1766c1f6c3004287a0a390582bb2b41002df6d78f68535439aa1fef0b6f87b7c2a021e3d0fcfa22b4100a1595054a826bc185ee8ed0552aa3b43fedf1ede8f6b4b14143dd1edeb76828942aaa1f950e2a82a942d4af6ed445682015cdda9b6d060785e0da209f6ed8431a6db4111dd6edc456820154dd9e6ede962858fb4ddbd2c5525671bb611ce17e70f8b85a5d115a0a050f33b7db585c9caed840087ffd3eda08d50a6a873543fce16b70fc787fbc16be1f5f0a6f87b7c2a021e3d785687fe4100a0c05050285654152a09af061782d5c3c32df6d0fcfaa3b5d1db8cc56b726a3b62aaa17830e76aace413321f8b0479858ade7320af50a26826850742145eefb6c5dd5c8199f6d8600ac9b4144a1e5504aa855543f2a1c550f27a6db4388216290bbb87ddd855aed6d042b66db6122ead6d79b68750ddada15d6f9b6ef5b5c6da0bff76b682f5bc6dbf0ad050285d5de81ad2c566b66f5b63ffe1eff0f6bbb5b6140ab0acd6b6c2f45ead9cd6dc45682015e4a9f56d8fffa95b42ebe08ff0e7fa1ab34adb0c010a1e87ffd92da16d50f6a8207c11be0adf4656725b7955a151f0a1e8294df4da1d4304618530c15860a736962828fc14221d4d1c20ad6e415361c9b4b36859bc100ac0accb36c30043bf21cd11f81859030cdb177577727e9b7a58ae40d0f1fa858334db1d83178f821ace02e17730fa5a385364dbc8ad0ffc82014140a1e4f0a1e8294c3ffeb6ad0a3e8750c118614c305618774c17a609970fbb87af4177a09ff0aeb859bc115e4cdb0f0c82a6c39360abb0413bc66456561e837dd6828fc3a9a395f14858796c12b61f1b0a4d8776c28f617bb4bd6851542caa09f9059c851e32f5bfdad13af877e42eca2f8111287eeb63e4617754ad08550c2eda1d7305bfbf6b5e35ac5ad0f8d8e57c3fba275f0eed82574e94dfdad8bca8305593429ead0f8d8796c1776c8750a3c854a416720bdb3e008526c38f5c5adf8d687c6c3bb6147b0efc827e412620ad1059c9d29dc589f1ad86008796c177609fb0faabfab438f2a8750b9c7fab618021d9905dc9b36b3d5b1ddb0a3d854a4f8021791059cb8b136d5b1fff6d568225c3cee175f047fa1ab62dfefaadde6ab4b14107ddaad8fffb4ab411be1ed76556f4b143ffef80d0508850fba55b0c017e568710410aec2ade962b90342b6dfcad848b83004287ad4ad7656c5b543daa081f4656c577dd3aa17756e32752b7a58ac4ad050fa92b61526f8ace256f0035081aca54fc56c78fc3b5e162f0fab87865198aaae4e456c793de15988ad85dfbc2b62b7eb0ad848b8593c2f6e1e170539a5cb3815bff2d0b27b5cb3fe5b08010fff822042fce14970b4bb4b15565ac2e55d9682d9bae5b17b74b96c297da58a1dbf05ef87edd565a9b2cdd96c20741822c00ccd96eae350f1a28c4d596c5a242e4a1ebf0adfa4cb3665b1f252ab987bbb265b164f1462828e43c2ee52cc196c7c952a5a09e704b887fac10360809057987bcc17e6088b0bb09742b2a5b1f253a39794b62f7ea68d0f36ad33438d61cf305458e025bc5ae62d0baa825543aaa1e1904ee82b7429ba1d577a0685d5d681a82b96a66778b63cda968d5a66b16e410d6166b1ff585dcc3de6c24d184f798b7eb9a165f449a879b52d1ab4cd0f418260dc62a086b0a35871ac14d6166b0bb9823cc39e60af30f798742c3e9615cb0ef58512c2a960a8b0f258586c2e9616f31c04b10b4a84eb7cd6c16710b63e4a176f0ef6827b55599d82de7e6a37342edec3cd04d0abf353f9a1daf04ec872e429761f1b0b3d82dec3e0a4edf0ef18564b3f9b1c537b72bab935f9bb399040073f37e81a80c504d0ae7336f9b14a56de6bd0343bda09ed5ce68735c15ae09a164ca76f371b9a176f61e682685279a0a9b0e4d82aec3b8ed608c9e6c769c7c02f9790b1770f361002645f0e24b2d943fbe3feb0538879c4769a6cf2c6e6c28457399f5cd840f8287d501a1ded04f6879b4163e1f1f7ac6ad333739bd6cd052fa5a35699a086b0e35859ac2ee61cf30f798302c3a160a8b0b798e0256d9a1ded04f6b3b3439aef58d056b73b37da4ac5b94ddca60536d9b1fff632675b3617a28acd4b46ad3343d0628c50ef6827b43a9ae3157bc6aab3629def58d0e7762b3610021fff0a6a82b543ebe15010f808e27c12e21dcd0e5582aac2ee608f30a45877cc1616380939156d3365e3e968cea66c294c3ffe16e970668274c3b2e14f70ecf87b7c3bfe088f6006878643bda1e6d05eb879fd98ea968cf066c7ffd8e9a1f170b3b8227c16be08ff0a87a94d43c321ded04f6829cc2e4a16d7043f825fd8b72bab8e3a6c7ffd801a1e6d61a6826943bce08b70ff78727c2fee1e190ef685c952d1a1d5762dc82c7b869b0801046487ffdca9a0a810b5887ac43b9209773e8585f5c3c321f970a92b7ee3ca9b08c90e2987ffd829a15a50ed28579c17de149f05fb878643bda09ed0aab8747c2e3e152547dc8dcf3829b1fff5e268525c3ebe1d0f0539a19342dde1e254b46b2935602a1ed70572ba68510aa1c6ee326f29343dad864d8fffa5e64153617db74d087b5c2e4aca4dcb46b16e45e3e82890435859ac2ee61ef36126c302c3a1616f34ddc6f136100229210f0caa1543bda09ed0eed85f6c3fb61f1b054d87a6c29761dc74bcc8b42dff42f5190e5c85965bf1a152568268720414e6) (ReplayFast.packedGroup 4 0x1f1705af85d7c11fe14ff0e7f82bfc2dfe88ad0ffc82014180a0a0504ca85654112a0a950a3782cbc2dae1e196962820fc103a1ded0ea6828442a1e087f744eb26743e4a0aeed3cec7ffd6b3a08d50bf38207c11be1cdf056f8277c2bbe88ad0ffc83014140a09950aca82254152a17570f0cb71942eea081d0508a4b14101e097178ceaa8736b3b1c530edfaa67428c60a630b1ea22b4180a1595044a82a557b421592d4ceec6745189c99d84b8a6275e33b9a6d04006c67614be0801554e8765c2c021d01445687fe4100a0c05050285654152a16e70e738799c3c32d2c5060b9c72c182e30c50ef6827b41422e89d0a8ba0cb4162daa9de44e87a7c2f3e88ad051c87fe4100a0a0504ca85654112a0a950f57820bc3aae1e19560e85fdda58a0a1f308f877b413da1d4d058f87c7dd13a8d8d0f92855bd313bf20d7c227a2774f1ad075148572277583ad2c5445687fe4100a0c050502826542b2a1d15044a82a5417be1ded04f6bec75d3ca088f0afb827dc28ae1d4d738ec28449d9697197fd0ac473f63beb1d056b8735c13aecc1cf58ec78643a9a0a11518e82ffc14de1d7f0e3faccb5da39a31dfe8e87dfd983a1e7efe8ef5475da3a086f660e87ebbda3b4ecb1caf8c57d2e323e017fd0acf93aa3b15550f92a58743d062f1f0a35823cc28960acb7b0e93b2d2e32b11d0e97bd6342a5db11d8600850f5943a81a10ecc82e65c01a58df0b20859f41536097506038741c3b6a17f4fb0ec2abc10de)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d67061b822dc156e167704bb82ddc29ee88ad0ffc82014140a15370f1b87e5da58a1e1904dbb90343a9a1ded04f6b9c7358bb091f6a0e879b43c9e09170fdb87ffd4f3a) (ReplayFast.packedGroup 0 0x164f0400823243ffeac5d054082ac43b92))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b58 : f 58 = false) (b60 : f 60 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 78, 90, 99, 113, 116, 121, 155, 169, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 116 ||| 2 ^ 121 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h116 : (2 ^ 116 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h53, h65, h78, h90, h99, h113, h116, h121, h155, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 116/2=58 by decide, show 116%2=0 by decide] at ek; simp [b58] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b45 b49 b56 b58 b60 b77 b84 b96 b103


namespace Packed33Bank.L2Data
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
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
