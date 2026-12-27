import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,false,true),(35,true,false),(31,true,true),(55,true,true),(11,false,true),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(35,true,false),(31,true,true),(55,true,true),(11,false,true),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 79791760605869319544422404)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 64325524299813))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288604825) (leaf 136902151184553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 59928820162629) (leaf 59929625501773))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644899552838074382)))))) (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 122609573945487)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 101553310987325458780586000))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 118211661586583)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 66526426865689) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136904298930377))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 141302345490653) (leaf 141302345474265))))) (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642281))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202577) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104664461525) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4342095)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4260201))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4358521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4522461) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 14698020880)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 13087719478)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38656098346))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39595999320)))))) (.fork (.fork (.fork (.fork (leaf 40401535092) (leaf 40535769206)) (.fork (leaf 5538369) (.fork (leaf 5620389) (leaf 5702319)))) (.fork (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355))) (.fork (leaf 6062811) (.fork (leaf 50471936591) (leaf 6243057))))) (.fork (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085)))) (.fork (.fork (leaf 97) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (leaf 37934023614467) (.fork (leaf 78582687194285503361908741) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 80999653353768227677749252)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 9346855575561) (leaf 44531361898509)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 79724190736521) (leaf 46731190509573))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 47832447000599) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 13745439023113) (leaf 84628054252200188107210772))) (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 2080595979) (leaf 34636696870927))) (.fork (leaf 52231030431771) (.fork (leaf 88253503491431971867082756) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 130303739076749) (leaf 96218744414351))) (.fork (leaf 131404458746027) (.fork (leaf 33538661834789) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 64324987412501) (.fork (leaf 33538661720085) (leaf 65425170161687))) (.fork (leaf 135802505322647) (.fork (leaf 35737953542185) (leaf 67623924883483)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362477601) (leaf 46734412128261))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 56630687883271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 51132727140421)) (.fork (leaf 59929625468997) (.fork (leaf 100344827885064449117683724) (leaf 114912724033677)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 46734814781461))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 105785658228184424664186958) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 64328209031205) (leaf 65427989127267))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 139104127590605) (leaf 148706731317236538923385004))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 67627683438675)) (.fork (leaf 64328208916533) (.fork (leaf 139104933028053) (leaf 136905641205973)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 113643491687329514818043960) (leaf 8255266875))) (.fork (leaf 68727732084829) (.fork (leaf 4243715) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4309257) (leaf 4243725))) (.fork (leaf 4292879) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4276519))) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4292941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4342103)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4325753)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4522431) (.fork (leaf 4407751) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 483339) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 100065222246416) (leaf 109960827043856)))) (.fork (.fork (leaf 483347) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 11677425710) (leaf 109962840309806))) (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 109963242962996)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 12214296630) (leaf 109963377180726))) (.fork (leaf 12214755382) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14362239062))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩, ⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe7076741b3a059c199d04cec03383d3a0e9d034e0d4ee0a9c029d0e4e832701276089c009d0f8e83c701c7786c702c74063a1d1c0d1d028ec3238123a011d0f0e070ee061c1a1d050e8087070760c1c041d040e800707fb7c1fd80fda1bed05f601f6877b60dec05ed0cf6827b007b70f76077681bb435d815db01760e76833b409d831dbc11d801da1f6d07b603b686db60b6c036d0eb6835b015b70cb604b6805b43cd81cdb03360d36829b404d838dbf06360236821b400d83f5a0fad81eb06eb4175a03ac1dadc1b580b5a19ad04d600d6c3d581d5a06ad0d560556f01560e56832b40958115a00ad87cb03cb40e5a1b2c0b2dc06583a5a0d2d02960c96c1258025a1e2d07160316f868b028b4045a1c2c0c2d0216c1058005a1fcd07e603e6e1bcc0bcd01e687730373605cc19cd04e6807307b3783b301b34359a0acc02cd873303334099a08cc00cdc3e981e9a074d0da605a6c06983a9a0d4d02a60ca6fe094c014d0f26839301934349b05260126871341898089b8213001343f1a0f8c078d86e302e34071a1d8c0d8de058c198d04c6806307a341d1b03460d4682a340518391b832301234111a008c1f0d83c301c34361a0b0c030df0e860686814343218121a010d8783038340c1a1a0c0a0dc0418381a0c0d02060406c00183fea0ff503fa0dfaf05fa01fa877d41be80bea19f5827d007d43dea0ef406f5c35e815ea02f50e7a067ac09e831ea08f5007a0fbafc1ee80eea1b7505ba01ba875d60d7405750cba825d005d70f3a073a819d434e814eb013a0e3a831d408e810ebc00e83f6a0fb503da0dda82ed603b41db506da816d066d704da00da87ad41d680d6b0d5a055a80ad43968196be04b408b5005a87cd03cd40e6b0d9a059a80cd43a681a6b814d064d4126a01341e35838d018d4346a0a340235e1c340c35021a820d000d61fd40fd503ea86f502f5701ea0eea837540ba833ab04ea00ea87b541da80dabfc35a815aa02d50e6a066a8135608d400d50faa83d501d570daa05aa80d543aa81aab02aa0caa8255402a83cabc1ca80caa1a55052a012a871560c540455042a801507e5707ca03ca86e541728072b0eca06ca816543328132be01941e95074a81a506a54152b014a0e4a832540928112b802507c541e2a07141b1582c500c543a2a0d140515e19140915008a8785038540c2b0d0a050a808543828182b810502054002a1fe40fe581f906f9417ca03e41de5f83790179433ca09e401e50f72c1dc80dca1ae505720172e1ce40ce5027286390239600e41f6507b281d906d9782d900d943aca0d6405650cb2c12c802ca1e6507320332e1a640a65013287190319604640865003287e903e97c0f48374a0ba501d20ed28369605a419a504d2806907a970752035286a941548054b0e520652812941148014bc3e481e4a07250d920592c06483a4a0d2502920c92e092401250f128389018961a240a250112870903097f02120412800943f881f8a07c586f102f14078a1dc40dc5c0b88338a09c500e20f62c1d880d8a1ac505620162f0e620662813141188018a1f4583d101d14368a0b440345c3a881a8a05450ca204a2c02883c8a0e4503220d22f829100914388a0c4404450422c00883f0a0f8503c20dc2e0b8403850ec28361016161984098500c287a103a1781a106a14150a02841c850642c0908110a00850f820782e07041b05058280c1074160d0405050c82824100417e1e040e050302868102814040b0e020602810141008000b87fe03fe40ff21bf80bf980fe077e41bf205f819f9e09f801f90f7c83be01be435f3057c017c873e419f009f3863e023e401f21f780f7981de06de416f203781d79f06bc02bc865e412f002f21e79839e019e434f20a780279c38f018f20479043c003cc3f701f7207b90ddc05dcf01dc0edc836e40b70337304dc00dc87ae41d700d7386ae02ae405721cb80cb9812e022e401721f380f39ff039c0d9c82ce406703a720d39814e064e4127201381e39c1c700c721a39051c011cc387018720439041c001cf0fec07ec81f6437b017b203d98776037640bb219d809d9c03b03db20ed9036c0d6cc15b005b21cd9066c026cf8236003643eb20f5807590dacc16b006b21d5906ac02ace1958095900ac87960396606581a59052c80960716783160116410b200581f9907ccc0f3037320b9901cc0ecce0d9805990ccc8266006661e980e99034c86a602a67e02981c99064c81260226401330f8c078c81c643630163380c6074641a32051819198246004643c320e180619e1a180a19010c8706030640833040c000c87fa41fd00fd386fa02fa407d21de80de9817a067a413d201e81ee9f0774037486ba415d005d21ce9833a013a431d208e800e9c3ed01ed207690db405b4c06d03ad20d6902b40cb4f04b400b4879a41cd00cd30d340534809a438d018d3811a021a400d21fa80fa981ea06ea4175203a81da9fc1b500b5219a904d400d487aa60ea806a90d5482aa00aa70e540654812a4115001530f94079481ca436501653c06503a520d2902940c94824a601281e290714818a068a705140114870a4185008530414001487f241f900f93e1bc80bc901e48772037240b930ce404e4807243d901d9381b206b24159202c81cc9833201324119200c81f49e0f4807490da482d200d243a9306a402a486524129002938792039240c921a480a49809207124189204480849f801207e241f1207881b8905c4c07103b120d8902c40cc4e098801890f4483a201a261a880a89014487220322781220222401121f080f090384c3610161203090e840684e0508190904848042078260e0806090d04828200827c3810181204090404000487fc60ff007f10df882fc00fc70ef806f8817c433e013e300f80f7883bc40de035e3c15e005e21cf106780278c31e011e200f10fb807b8e07701b7105b880dc075c60d7005710cb8825c005c7f879c039c40ce21a700a710138c38e018e2047104380038e1fb00fb103d886ec02ec603b01db106d8816c066c7826c006c43d620eb006b10d58c156005621cb106580258e08b000b10f9883cc01cc61b300b310198874c034c7c0a603262093100980f18838c606301a310518808c070c706180218820c400603fa307e803e886f4417a007a3c3ba01ba205d10ce804e8807461ed00ed1036886b402b4701680e688334409a011a300680fa883d440ea036a3f05a801a8875441aa00aa219518254005443ca20e500651c34a014a202510e280628c08a010a200510fc807c8f03c80dc882e4407203b220d91816406644132201901e91c1d200d221a9105480148c39201922049104480048f87c403c440e221b100b110188c3a201a2205110c880488e01101e1107088184068460a1002110e088304010478204000443fc20fe007e186f802f8407c21de00de1c0bc033c209e100f00f70c1dc00dc21ae105700170fe1ce00ce1027086380238401c30fb007b081d8436c016c380d8075841ac2056019618258005843cc20e600661e1a600a61013087180318408c30430003087e841f400f4386e802e8407421da00da1816806684134201a01ea1f0750035086a84154005421ca1832801284114200a01f21c1e400e421b2105900190c3a401a4205210c900490f00900f10838840c4034420a21808807084184204200821c00403f820fc103e00de0c178007821dc106e002e0fc3380138201c10f60076081b061ac00ac1016087300330702600460803043e801e8303a00da082d0406803a83c1a800a82194104a000a0879060e4006410d208290009070e20062081104108000830fc007c081e0437001703e03801d8106c0816006604130300c00f4083a040d00350382a000a0439020c8004818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e529a14c2f4c3f052429840e87f442ed128298b0282c92605317650fb48e5c4171609f30f058272c3da2230099e4c2c6c41e123c984a48569412ca0cc90494828ca739336c90b0d87bcc3d961fb90b2c883226d930a9d05c98324c1526167d04b187ee43d9609cb0f79827cc7712171b1338483261726161b0f0d8246c3de609f30ef987b2c3b960b1b04a5820ac2fd608790be18769412ca16a50f298201417a61599068282c5a64930b930b79857cc3de61df30b0d8ee243e363e709824cfdc42d1120498f298258c2b652f89843485f926f1316810ef88332277130a9d0ef58586c2f861fbd06494b626153a0b93134485f0c3f7a094306498fa263ca6161b1b44c7bcc1635268985c9877ac2fd61ef30ef982c6c12361e5304b18324a71131fa9043c4a226172616f30af987bcc3be61deb0b0d87c6c2f863309864988c2619661e529e84c794c3fe60c9a9a84c27cc4a131e2b05924e4262d4a080505824c4262b360b9b0f3d8b8263ef627609b04c76943e863c089d04ce40416c60d589904c2a7475620b929e04c2a7410f21ecb04e587bcc13e61deb0b0d82dac2f8637f1854989fc6187a0c5c9df8c2a7417260c3d05518d7c43ca52df18bc8830a26be31da50fa185f0c10f21deb10f8c7bcc3d953ef186b1883c25de30a9d05c98362c2f16084b0f79877cc3fe61deb0b0d85dac193636b09478c268c18b930f18fd48e78241e316a30f294fdc674e20b431bb8c2e4c1916168b04c587bcc3be61ff3058d85fac1a3621709cb8c252419d21f690664485c62f863e71864982a4c12c6267185e98794a74e30a9d06458cf44153a098b1e5887fcc187a0d1b05494a1c612920b930f14824a42fca1da50f2982a8c60212bb185b88262267630a9d05c985bcc2be617f30f79877cc3fe61deb0b0d87c6c11d636b185498317475630c3d05518cac62f8622b18fa18794a79630a9d05c98322c2d16098b0f79877cc3fe60d6b058d85fac1a360c5d0be182a4c3e863d3185518794a5a631df30bb54d4c63de61df306b582c6c2fd620a09098c5a74157a2a309718c200414c21e610b404e8c613460a929518c7af43e6532318b4e828e42efa0bd89618c33e42df20bd69218c5e4c16da0b33063a4c0c61ad60c5c9018c242c3e161ef30ff9835ac1636081b10504cf4618ba23d18f79835aa7ba31da50f294b7462f8635d193888246a4ba31763062e4e7467da21e1a94e8c7bcc2c3531d18b0d887463de60c2a9f68c27cc18d52ed1852187cca6da31655056a87f5275a316db1ff08316c16da3cd184938327259a30c0114a885db459c20c9d0fcd8589c124e179b061d82e6c18b608bb0b6d826a415e20b4105b082ac472a309a10b244a54618020d49112882d842dc20b410bcd88a4454a31f9b069d830a244a30d491dc889d04113a164905138249c2b360c5b0f1d85b6c1852166905584ee461a9217931f48830a43c76173b0acd8596c144e08e718c8c327443230b6d15884fa461a920d6904b482ac42c920adb1948c7e6c187522918bc98266c2f36159b0fcd8289c2ece3ae11670482463d4209b09f88c20742ed12f11862e82e0c144527118ef985faa7623344106144ac463fda15d29988c35242f260d3b06838789c2ece2ce106148227416d20c1d054a85ccc2ba5261186a48e0442b6208db0b6d8566c18b61e3b049388b8270230c010b508b98260230d8305194804663c20a949ff0c35242f2608db0b6d8566c18b61e3b06b38249c185215d3060e8227273c31639043c4a7863f360ada98f0c59942ba521e18fcd8b3827dc30a73054a4bb8614e615d29b70c566c3c0d26e18fcd8789a75c3089d05b68cb86183a15d29170c30a41ad2089c9670c789c2ece24e199008327271c3169d0f938599c2bba3f618f49835f43b2537618acd82bea4ec30d390f9c4ed861802169d058c8285c136e178f06a785fe42fc2258105ec885863f360c7a9f30c5d845cc31ee105a04d9862c7223009330c2004129216110f0882cc244c3332106234f18612920b930f2982c6c19361ef30ff985bac10961f831bd0c5a44199127a184f98272c2f712ba18bb5877cc3e3523a1864a8c804163a0d6712d0c566c144d39a185cd82b1a53431fed056182fd243431dd30ae94fa86153a0b930b798f28464413aa1854e82e4c1b162fc11e50c7bcc2e061f031d80492862d3a0b3d065e8764a61431da50bdc48286428223209f90c2004680209489b90cd5042b25272185cd87dea764315e105a04ac8614b209d89990c2e6c2c4d2321854e82e4c52421f0313108a5043ca52921854e82e4c3f860c230b818d8861ae61e529310c2a7417261f0317604c886153a0b930b79857cc2fe61ef30ef987fcc3bd61f1b04758e7025f830a9d05c98362c2f16084b0f79877cc3fe61deb0bb58326c738321410f29835cc52820c231760c2d0c18b936c184a482c7c19913ac184a487ffc123e0cc89160c77b411393cc1844e832746983081d0bb6830a271830d490af485fa4185120c18474833443e612f41857483244116127418fed830ec2b361f9b06b38789c5a833201044e4d5062d3a1e0306018577252830d7306c18288a428309730fa18308a5c8316490f2485c2474831ef105a04a9063cda090d064e4890616123c418f3887e22588316390bdc4d1062b361e3a9220c30042d3a0ad90bbe82d0410420a3897c0c2e0c196937818654832724f030a03061c4ee062b361f9b04cd830ec7b030b410b84859226b031f9b12c0c5d9c64023c8094c0c300418760c7b13408792410420bd89340c30042f360c3b05a082c242c913c81856d834ec3c4e24818ad8826c41a92089d064e835a42d520c289b80c7f6c4e03159b04cd4ec063bd61fc29580c2494168a17e49180c33e417713d018ed28e4025a030cf905dc825944c0139018fa1831e2520308d905a04c4061a7609b11f00c7f4418512e01861485744168126018b5283594100a09049900c90042f25220184008252414de3401940085a0248031f7306798574a500315f30ef985e2c1991) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b597948d2a42c7128b585c988cd410661639066587bcc2c56161b059285814152523359e928d4a47c692d359f6a8c8d47a4a3e350f798e9541b0633d49f1ac2e4c1a56161b0bf282a4c3b4a2670991ac2004153a0b9304198cf543de6161b0549830f459d21f7115ea8c9246d923bd58f9085a0257ab33951be24cf5612920a9d05c98362c16363a5506648794c3d3a1fa91b044fb5610020949054e8f55462520cc90ef887ea417e217f11af88dd543de616f31d2a85a043d3a15c111ec4dd561726161b1dc48324c152617d312ac4f55617263d251f548794c48aa0aa31d2a87bcc1a563b890bf2856947dd13a5584a48362c3d960d6b0664898842b4a3888922ac2a4c2c361e1b048d87bcc13e61df306c585a6c2e5623c90bf24ce5610020a9d05c98340416022c950b8187c0c18a617c30ef585fac3de61df3060d85a2c12361e891ad48324a592b0801054e831747ee20d6b05b587a243de609f30650820243fe21f210b0d8272c14363d0112d44d45610020a9d197287a54542a37c50f0c824643e9e326510b28a052542b0801054e87c042cae0c5d1fb8835ac54d20988940ac2004153a37c50f0c824643e9e326518b28769417260b7117b48262415260c8b0f798cf2253cb0b9305498586c3c361ef304f982c6c2d360a330f294cb9610020a9d10928b3963c3209190ff387d3c64ca216518b28769466ca1ef30645826241ae20c8e99b2c2e4c16361e530b5182a4c16e22f689cb2c22b418aa225898b2cf9142fc9216584a482e4c12ca1e29069282624694a0c8a9932c2524774a0a930b0d8346c3de61ff306c587b2c13160cc90f44856943f520bb89dd2c252417263aa504c48322c2d161ef30ef98362c3d960b1b0b95833242b4a17b91e1485f92754b0b930b518fc9412ca160518528d2963de61ecb058d88ac42f7130a58b1582c92414b1f330ae94fc9617263d250f29876943e8617e50bdc887c41a553d2584a482c6c19361ef30ff9834ac10963a449092c200412920a9d05c98bf1411021e1104888595c18ba360906b585dac3de61df30b0d87c6c7f8b20f105494bf16738a37c5840082a74172616810b798cec43de617030f81877ac2f8539c5840082524153a0b9304ca8297c540a26450b518cbe43de60d4b066587b2c16361e530ed287d0c7c8a17e50f14878945ed209890b1c8324c15161e8b0bdc82d8c13e60bf306ac8252c11961d990aec4f9162e561df30b458aec24c8b16a319224e916199215a50bf24c91612920b9313c28794c16360c9b0f7987fcc1916161b042587a246df20c9293c2c76943e86308517b48262419260c8b054585a2c3d160b630f79827cc3be60bf306a58332c3d961e2b0b958232c2fca16390bdc835642bb20a0505924c2166e0a1ef30b15834ac55f1370584a48362c19961ecb066482524620a17e50b95877cc2d1630f10f444c416129216050b1c821e43f521e891a8482a2a540b094905c982a4c2c361e1b048d8346c5ed21ef304f9877cc3fe60d8b066587b2c16360c6b0b958262c3d120b710664856943f5217e5177c8794c3e8639e0977cca4a4172536f9866482fc42fe22558957cca0a42fc932f986458aec245f308011f5085a0259f30a9d0f4e826742b3a1d9d05ce88da474e233b10f448262441723079040082524120208090ff88e0e43c523c7905498586c3c36091b0f79827cc3be60b1b0b4d85cac50e13c79854e82a8c187a25991f5489564192530798400825242d023e590b088784412220d1104988d82413460b930fff82a4c2c361e1b048d87bcc13e61df306b582c6c2b5617ab0bf588c843ca60d830be18230c2c1a1fad0f5a4c2e6180a1e44905cc200412920a9d0fff878f4147a3e6905498586c3c36091b0f79827cc3be60b1b0b4d82c2c2e5617ab0bf58a1c42f8608c31c1c85a042c221e11069885e542c1938398400824043be23ee8901cc266c2f36159b0fcd8289c2ece2d4095ecc341412ca366091ecc200412920a9d05c98e9c43d12098904b8827047dd215a50fd482fc42fe238d9061e8360c63d22cd985498d8247d1124d99b448794a71b32e59055189664192625590fa185f0c3bd617eb0f79877cc1a961ecb0fa5857647411255985c98794c3bc6171b10acc27cc14353e59920c8ee625cb3080105498ba641a3609c10ff98dba244b328591c608b3843f361f470b6389e6250b31e3b069d8566c3f360cc70fa389e66131a174c9dccc200455321fd71d388bbc467623971138c496662c36091b0f79877cc163617eb19044ba6615260d3d0f0d8ea6613e60cea954cc200412920b930b748ac64178a17c50bf2834ac2e561ef30ef985bcc2d1627198b4087dc413112b1984008252474e233b10f44826242d0216c104b88fba43f520d31048582c2c3e161ef30ef987fcc1636091b040d8c824152524198400825242c221e110488823242bce16e906988242c16161ef30ef982c6c12363bf10549497a63ffe0a8d062b4a7a67252094698f4c2a74187a27289f74c25245de20cc89b74c262c131126e98eea828b275d30bb90bdc8230c3da122e996748db2478112ce985c987d0c4c4238e995d08794a51d31ecb06b58988410f13f698f79877aa5ed3161b068d87bcc3fe60d8b04c5885a246d3080104a483204176217b10fa482fdc181e304890b4ce5c413113e69854e878f4147a266985498e9a66ba20a229534c7bcc2c360b8d05494f1a618022ce10fcd85e6c16821d910ad88236c2db6159b062d8359c124e24e095d4c766c17360bda91d4c7e6c2d8d3da985e882d025b53179b05a04d6a63fe239a892d4c778c192539a984048778a535309a3069e4c6a62c363a3090d4c22842f713ea98ed287d0c2f861deb0ff587bcc17e60d8b0f958e5c42fc934a985c98332c2d961ef305f9877ac113632b09794c2e4c2fa627298549858e42c361ef3066548ca618520a951b70878ea6a531ef31294c332c2c7139298acd8236a52530c330bc64c4a617260d8b042587bcc3fe61deb0b0d8326c2f860a931e14c7d0c2fa6) (ReplayFast.packedGroup 6 0xd8b066587b2c1636172b1496833242c722b0106688794c3e86087897e1c352417323ec3061485c9410a23603187e85b643b760bbb0acd82e6c2ef6097b13b04fb0e18021e3b049d82cec2b360b9b062d87f6c3f760a87051382eec16f60bd9069c85b64500616ad0b128be0c2c921e49064e822742ede09830af887c24184217ad0f76830fc3faa1da30baa82a4c53ca161b06b187bcc14d61ecc9621c5a742f260c830f4185cbc3bf20c110b568be0e18020d49154182d04173231830614878ec2b361fdb0bbd8792417820cb898c1c5c9410a20af10b5c879243ef60b9b041d4aa0e1a92099b0bcd8566c3f361fdb0513834ec3c923b5d064e4820e2d7a16429f81c5b6417b12f038ac8856c26e071e4919488b38276070c210b1a87f5416fa33cc9e81c30042d5a1e490b2482274184208890ae687f527c070bc1041087ce26c072803187e4980e2f260af10f2487f6c1876159b0fcd8359c1a0e272d16704a00e18020d4905cc8e7f418521e3b049d82cec2b360b9b062d85dec5dfa0b7b12fec2f044ec139fd8578821445dfa0b9b04bd8b8225dfb083b048387e243f0a0a94957ec35241336179b0acd87e6c11b60d3b0ad882e44185130fd86a482e6417b21fbb043d8566c17361e3b0f3d87dec18520d39042887ce24afb0d490bc985e6c40721f9b05f6834ec2ece2ce11a96830a254fb0ccb0f658d98244fb1f4306928794a58fb08010b30825842d01387d9ece8ee7250fb1fdb061d858ec2b361f9b0b2d82c9c1ace1e2704b38a972477b080104a485bcc1b1625bd92ce85a02737b09a50f294a6f6150e1e8704c38566c3f360c5b05938359c3c4e1e67152e48af63e36321c9e5ec340c49792cbd8b2d8229c6a8124bd860085a7416321719041c82ab45e7b1fbb063d829ec2b361f9b062d8359c3c4e2ce10f338cd724a7b213d062e898842f7a17b8909ec2a7417260bdd0fee8208c3e8608c30f29824d418662f80961ec242c2e161ef305f982c6c3e56321d0bf24ff7614520c2897eec5bcc2be617f30f79877cc3fe61deb0f8d823ac643a2f1092eec2a741216399d0f7982e0c60613edd8b4e8296c46ba165b0b018200c114e15dc916ec27cc14553cdd8b7987bcc101534dd86c58332249bb0d4904cd85e6c2b361f9b0fed834ec59c21e491daec32a418512b5d90e887a1266bb2bed044e48d761336179b101c8566c3f360c670bb38afb459c1215d8acd82a1a7cbb265d0eeb87be417ad265d8afc82fe42f9d2a5d8b4e82ab4193a089d15f68d176100616030aee4e17613b20801054e8596456420c5d1fe685a024f3b1df90eeb4ee76153a15fd104e4ce763fe6239d8475831727b3b1ff304754b6763bf20b0e9acec59b41499259d8ba883322733b090b0f8587bcc3fe60b1b040d8ac726d3b0c010b4e82c642e320bd8994ecac442e39229d8bc98266c2f36159b0fcd8339c2ece20a4984ec7a342f99209d85fe831727e3b1f9b1a8e4bc763de609f3058d82fac563b321d05114cc763f361766918ec359c2ba53d1d8bb38574c6a3b1e271ffa494763d960b1b1e808794a623b0d490bc9830a41ad20c1d05588574c16da0d50990ec2e4c12e636209e0ec7bcc3d352c1d85ac879e2683b1df10b4049076185217d104d84a076479a16da980ec96043faa3fed8fcd87a1a5fdb0bed0ae94dfb6144e08e71df6cc64411392bed8bc98764c2b261e330bd98574a6bdb091b0649497b63c92329112c04a7b62cb608a698f6ce8b4168121ed86008352413361e3b1376c2d0413220c289576c95b416120bd11c764f3b61a920d3b0b5d8fc44185138ed8bfc82364136208db0acd8256c13f60bfb0bd382184180a0a4504a282f5418ca0a1292b6c30041a92169d06b785fe47b5a23ad05a08266c2f363a2d0acd87e6c3e520b91055487f6c3d761fbb0f0385d9c3f123201054a87e1417b20c39045e82162475b15910fe74f6b618020d490ad88236c19b616db0acd82e6c18b6099b0f1d82aec1ace08bb05838249c168232011856830a410ca090912144c2b61a92179305788ccb43d52272d8fb682a5418ca15d29996c5e4c13521f1d04528ac426a5b1f6d0ae9494b67ed20a229c96c566c128d292d84a482ba411d20cc89f16ca78413612e2d8f628ed826c5b1fdb0acd82fea745b0d4904cd85e6c2b361f9b046d8c402685b27410b24490b6100221a9043c4a0b63cea080d0f1a480b613460c4c9fe6c7a642bb12fcd9918857726f9b1f270aee49f3615aa15dc9de6c28e4646233cd848185772479b0c5b04934f7362eda3ad096e6c30041ace17670acd87e6c11b6179b0ad88bb363b220b409b66c79b472c926cd840082524153a0b931cfa85ba42eca0ae5067487da46fea258d0440878441222165718a68f5343d3a0c3d06c18b3627a9b0b93147487bcc2c360a9305e988ba2629b35f111268a3a43de61deb0b0d85f0c152616a3167448936153a0b930f4e8f024118631a90f7982c6c3ca63bf105498a79412361df30bd585fac14461fff0fd6858326b1b0a030aee49636153a397106c582e2c2f161f8b042587bcc13e61df305f987fcc1916174b0ef58586c3c16088b05a58272c2ed616cb064d8324c1526330d04ce8c822661b0801054e82e4c481a170305e98794c12c60b6306b1831743c020b010b0485a242c723ae906ac857643c0a22009a06c5fb41851240d854e82e4c7d5217c30f81883c27feb1fed044e4bfd62b360d669bfac2004153a1e19048c87f9c1a0230291cb88230c4f420b8a9cfac2004153a2ce5054e82e4c48ea317513ba8ded43e06088304ce85e742f862bd50ef585fac3de61df30b4587a24131209711d2a49dd6100209490f08824442cae0a0104808b3e46a2a0b4316e88db2262eb080104a482a74172617031bda8784412220a0104808b3e46a2a0b431ce4491d610020a9d0f4a8780416021d9d0fce884926f6b08011fb887a24131226b504b88b3e457aa0b43192485a0419421f21197c87bcc3d9625290fdc49ad617262d35145a892d47a4a3ea90f2985a8c48a9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b120e4c1ee66221f9b061d8ff6a5f770d4919008359c11ce159b0b2d87f6c2e760c290ad48d84c2c5a2fd294ddc9cec6576361290ddc5c244d753ebb8b4785c242e8a26bb8b27857c416123592995dc30042d3a162d198887e6c2f360c3b0f4387c9c2c921e49191d8ec0c1681273b86a4856a418521e3b049d834ec2b360b9b0fcd87f6c3c0e0a87051382f6c2f36383b0b16859244476323b8b8489f4a44770c0105a0878b42c9e1f091e814e0ee191e1f451f2d8df6c7fb71e490f388a96a6fb70b930b968593c3b463a9305498308c2c361e1b0f79827cc18560b1b04158794c1a0a1eb30659858943d0a0a950fd285a3a79b70c010f4088d6c195a09f10ed187e24152615f105848586c2d1e1ef30f52830ac2d09235b8b2489a042be217090b478593c3d4a23e318e885a127cb71ea31b358f16c1525265b858482d0274b71fed0b394a96e3b46325b854985c1478b71e1b04f9820aa68b70c0105d0826842ef1285b860083524136215b10ee885f444dd9279b8f87890ac3fea261b19008359c2ece08e70acd87e6c2cb608db0fed85e6c2e7616ad0b24879243ce2289b04eb8dc6c1b163aab0f7987f2c5cd5289b8600826c42b6209a105e082d026e370949108d828a419920c8f0ad2833443e8a1da305dc85c143d961ef30fe54846e1a920c290ad48df4c6c25261b86a485e4c5f5615a90ad285ab449ba2a6b0f7987f2c5cd63eeb06148cc443c76173b0fcd8566c2cb60c3b046d8289c11ce0c9d044e887ac141a21910627487ae421609d69f75c8bac13ae25ed0f388323c3e8a32eb8ed185c1245d70d4905c98283419a20c4f05dc85db413960c9d1b818b38413e60a27069382bc411521f9b0b8d8566c2cb626810f298301c2e0e08b30f3282a525cd70c8f1b35c7d143d46092506824a9ae17261ecb058d8bb2c46021e5305a8833443ba609d713b98ff8413612fab8b5682524172638ab1d5583324145233110fcd830ec3c921e7117558794c5d9636ab0f654baae163636ab8f7987f2c72953aab85c982e2c109609f30ff98272c19362ecb0f294e2ae17261f931b958323a415709d70bb682834189d372b84a487d143d460925068287f2c10561ef304f98362c18560c1b0f0d8332415261f1305148cc443f360c3b0b24857c4685616a50b424d0ae3c5a1de29215c25241726223314398fc2c6d961deb05f587bcc13e60d8b0f6582c6c10560cc917658794c1a4a3ecb064787a8c1a093ecb8fa28323a5d971f4318504db2e12920d4905c98288c4282238b0f7987f2c6116324b0614878ec2e76159b0b2d87f6c144e08e70f24879c442961e53064d87fcc10960cc91ca5c323c3e8a1e2504824852e2f261dd30bc18574c189e1fed0486822726497094905c9828a41992084b0ff98326c3ca6083305e985e0c189e090d0bb68dc0c3ce21f05064748e2e12920d4905c985e4c1b160b1b06648794c14521dd30bc1830a4189e1e3b0b9d824342b36165b05138239c2ba61fed044e8c22e2c5a36129045c7e442b613f0b84a483524169215a51c058275c53e60c290f1d834ec2b361f9b046d87f6c2f36210b860085c342b6209b105a882f4417720b410f6582f043de61e490b0d8d3ca70170b930668823a417721ecb04e587bcc13e60a0b0485877ac2e3617310511885043ca617830f484a7ce1a9209d713b987bcc2c36170d1a79893744bda32b306548f3ce2db623cd064e4d3ce2c5a172d0b2788f8c2d1e377305498768c55d937738fa28abb24ee70b930bc987b2c163623010bdc82d443c861f430f2985c343ba609b1046d85b6c2b360c5b05c38251c1ace09270ae987fb43bea1f1d0bb6834d250e7094906a48245464020d670bb387d9c11ce159b0fcd8316c2cb608db0bbd85e6c16f6173b069c830a414523d33066485694716609d71959c30042e1a09b10ad882f4413220b409c59ca4b419a20bb90f6587bcc12161deb0b988288c11220983055c82c3a7a670b9306c58212c3de61ff30ef58326c1446214104c18794c2f060b0f0627859441571223386a4856a4159236130b168ef4c64020d670acd87f6c5fa716491be9c34244fa71e2d0b274ef4e12920b931fc98c34c3bd60beb0ff587bcc13e60bf306c587b2c1636082b0f9583324525a0c8f0fa2878941a0a24d30f518f74249a70b930bf2889f42f7130d3851188504103a0c8f0fa28e54c3de61fcb06868bb8c4e8216250f24879c41209395384a482e4c1b160b1b06648a4b43ca61e250f5185e0c1a0a0c4f04158243413e6342d0595824242fca16a50b474fe4e13ae1fd1040e85c341362281d044e4ce4e2be223938684824242c9e35938b4788f8c11c631d106c24c64e47c608e315ae8586a5d270a9d0ed18ac4c2e093a938bf58d24c3be60d631af64f24e3f7a0c5c9649c22f42bb9349385c9877ac2fd61ef30ef982c6c12363fc49789c56641109371385a087824186217689589c58f42b31331386a4857c42cd20b85062c85de24a270c7d04ac4e44e18b20bd89489c5a7412121e450522833f414253613840082524153a1619068c82adc131e0c8f0fa28768c1526161b0f0d87bcc13e60d8b04158332411e2170495f1c586c6a62091a91f1c5d1411c60c9296f1c26c416f23761046d4e78e5e061591066d89c8415713ee38b318e3825dc70d49198887e6c1876164904b4879a4113a0a9506938596c2e0d38e384a48768c1526161b0f0d8246c3de609f30ef98362c3b96082b0b9583324525a1e2504788e4242fc931638b4e858d44cc60b3d0aee4d98e12d2089c9331c5a743faa0b7d0b1a4c98e19a20cc89131cf80c18013c639b918c80258c70d4905cc8ba8c122a17250bb7830a43c76093b0acd82e6c3fb60a8705138319c17b616490f498f40c2f7e1f090fa2830fc3c5a2fc29751c30041a9228a30614878ec1676159b062d87f6c2ef60b7b12fe87922514708510578879243fb63109041d4dc8e1a920d6704738566c2cb61fdb0f9d85cec185208510578826a43c3a1e489091c25241726161b048d87bcc3be6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010ec885e4463d9206f8fa28324a7f5f251d05c94bebe53a20d6a9bd7c90b42d0127af86a487eec18f6159b0fcd8266c3c760adb1959830a2735f0d4906b385d9c11ce159b0fcd8596c11b6179b0b9d8cabe136232b31f004f2be2f26083104d88236c2b3617a706b387b9c3c2632010ae98599474b53b2f84a482e4c3f8a08049197c7e945a5d3d2f8f51822125a5f083105ac85de415f616fb0acd82e6c11b61d9b1827826c24c5f09490ed48be22545f0a9d04c58ddc43fe61fbd068d8324a485f1fff045a859b2505f0a9d05c98322c2d16098b0f79877cc3fe60d6b0bf58346c6e9e0c9296e7c249c113935cf86458262c3de61ff31f678346c509d3ecf854e82e4c1ad60b1b15274eb3e16c6294e9567c2a7416361f1b0f79877cc2c36176b05498913c192530cf99278794a419f0c291fa7c22744b421e3a9ba7c32cc12c627f10be14ad3e153a0b9305e982a8c792617c29aa7c5e4c1ace1ee719fb4a53e153a0b930bc58212c3be61ff30bb58326c549f3d31062e4c93e153a0a9306498568c12c60c5c9227c568c3ec60c5c9427c2d8c1925304f9f3083002409f1793068385d9c6aee0a9493c7c57ec3ff6368e95c7c2e4c1b16084b0f7987fcc3bd6161b064d8cc241845318f9edb82e4a431f0b93041985f4c4cd1368f8602859124d1f2a8f06004ea3e16b216449547c26c42b621dd117664f23e16362c8f9fb48308a691f0d7d0aee4923e1292161b17b487bcc1ae234dc9f87c5a743c76093b069d8566c17361f9b0fdd85bec2ff615fb0f9382f64180a1799059c859142bba1f7d04bc4983e2d3a0c7b0f938ef32641f0c0104d88bc0c3ba20b409a07c2e4c1b16084b0f7987fcc2c360c9b05498fbc4192527f78bf28324c156617a499fbc59cc2ba523f78f1d85cec2b36165b05138239c63ed29f786b18794a63ef3bed0bc9487de736e27b717dd8eddc40ee1ff51b9b8ecdc1a92179305068313c2d5a37770614878ec2e76159b0b2d8dfb26eef3393040e8d0b276ef0d49047c833e43e1e0b0f12bb8af1a6aef1f250ae9495de3c760d3b0acd87e6c3db61fdb0fdd85e6c191e3e5b113b8c71c2c912277860085cb42c9e361319e38f36c2d1e227b05a0481de5b3a279b1a3d8ab1c504d27b786a48b2dc2f361f9b069d8af1a7b6f1deb0b0d8288c17a60a929cdbc352415920a29139b8245464020d670bb38566c3f361fdb0bcd8e2dc596f0c010af082384168138b786008dd1c3f12324705a08dc8c161d373795a389e6a4e6f2d9d199b4ecde2ff209d6959bc77ac144533379d6b87c3c19f2279b0b56830042f262c370ffa8778419c20b410bcd8ca5c40721f9b0539888de2ece3c379a968b382586f0c0106a485e4c2bc217e104708275c1682099b0bcd8566c3f36177b0f038289c1af61767069c8875c152a1ea904528ca7243af0949055287f9470163d3306644eb5e18022297162b8f95c6cce16490fed820ec1876159b05cd87e6c13361f7b056d8a79c674e16f905878275c2e4a0b91065882a542cf21dd10f9c8855e17320b409f2bc5cb42c9e30c71ba387e2418761f9b06838d79c15292c57988b85ab4180231970af0823841682099b0ecd85e6c10b6159b05cd87e6c18b61e0705138339c2ff617670efd89a9a632f0c010ffa8778419c20b4112be8ca5c618e164e994bc9c5c1a9122978600835242be2324716f385e24622e3e170ffa8d45c3bc20b41138bc266c2f36159b0fcd8781c59c22d178f5482a526a2f0c0118638593c4afa3b20988bc5be42fc209d69f0bc30042f2615e105a08266c3b36179b0acd82e6c3f361e07051382f6c2df60d7b0bb389f9c2cca21a11e3349f9e1a921793054a87aa4114a172512b34b79e2d5a25e69af3c5c94161d25e79b338c79c53cf1ff516a34c79e45ce16f905878275c2e4a0a9518638593c2e1a2efa9173c35242f260c8f1f2d8f19c152a08a90f54822942e4a1e490fed830ec2b361f9b0eed879ec15f60d670f138959e127215d31e1385c7410e6088905ac825e26ccf1e0706838566c3f36099b061d8851a78cf0b93055287e942d1e26270b4287bcc14561deb0b0d827cc18460c930b8d88c22674f16490fed820ec1876159b05cd87e6c13f60bfb06b382b9c1a0e1e271353c35242f260c8f06028f96c4e4e1fe50f5482294784e171d0ae98593c2f6633c70f2285a3a4e4f1793054a82a942cca1fa50ae985a3c3eda26270f79877ac2c360a2305498260c19461f329313c2e4c18560b1b0f4282d8c3ca53c2786a485e4c3d5208a517f685c72504f0d491f658323c638e16490fed8566c3c762bc79ea3830a2678f0b93047188f8c2c361ef3061582c6c737a1e8498e3c35242be223930614878ec2b361fdb1fed4ab1e2e5a091d1f658323c6c263e5b0ad48901c648e2f469863c2a943f4a31930b474bd1e7cb6257a9ba3c79c4191e1f45152d4ad1e6f0e22470b568b51a7a8f15a91b094b51e4a8e2fbb1d234951e1a920ac9126e8c11c428f0c010b2487924648e0af105a04e91e191e1f45183d4c91e16123eba9123c58b4688e2fbb195d4d11e1a920ac9126e8da1c608f0c3b0fcd8b3844b0220aa9bc3c35242f26347b056488a1c2c5a24dd1b4387f6c1876159b0fcd8359c1a0e2ce11900887ea6d0f0c010b248792415e2323b05a048a1e18023d0719008359c2ece159b0fcd87f6c2f3623070b568792415e20b41064787d14437523078b56859227a0f0d490bc98323c3e8a3e5b1e03886ec480e16490fed830ec2b361f9b06b38341c43f62ce09e03cbbec61f62ffb1203cdf6c1a0e1da30fcd8c96c18763c4097fdc30041a921793126e8592416821fdb061d82bc42b361f9b1b818359c1a0e21fb8f5487db440212efb860085e4c2e5a257d05a082bc43c9237030fed89d043eda159b05f688c7261f70c0106a4895ec49ba0b410578879246e061fdb0f548566c4c061ddb0444495ee180237db0f038341c2b361f9b04cd8776c18f60b41044482c3c44f70b5905cc82f6258f70a3104304d1ee5f7629ba923dc352415b6) (ReplayFast.packedGroup 6 0x179b0b9d879242c92716185a083424c2c30af10614505862d3a179306819c9842b2609930bb98574c2ece1f9b0f938983c137a15dcb930c300418ce1e6704b38566c18b6165b04cd82c9c14f6163b05a0889fc10421e48b430cb1f413b1486186a485e4c151a25ed12ef94804617e15d3068482fb4419d57a1854e82e4c18ba75a106b5832cc591d4ba184a48249456020ba3054287a94160a08f106645368611a21674bad0c2a7418ba09e310ac82daaf3431f633890566861a92099b0bcd8566c3f361fdb069d879242c9216f10684830a2ed430a91055a55a86100209490fff82ec42f621fb1043885adc3dee15f70bfb8283c2e9216ad2850835142b8a16c50487831dce2421f633d408e9a4192550a185c987ffc82420af319008243c1ace08e70acd8596c3fb6173b0b2499204e24265013c9087e4c631e0c930f799d00414d6096b0af683434159a5040bc90c7d8c2ec60c770f8482bdae2434a8105c9544862ec60d63244050486153a6b410611877ac2fd61ef30ef9830ac14d6096b06b582c6c12360c5d0ede94b041a1a57c1312083004153a0b930b6682b342eaa1e7d0f76826cc113a27410bc28789c3c920c770fcd87a1c4d020c210fea55f0617261fff0f2997c04121e3edd14de9f7042bda60c1056682bdafb834dc10b669870415ed4dc18baa87d5415ee0c0114de8a1f43faa16490f2483084a383170905a058706be02090f14de8a1f4cd82164905e68340c146966c186a49e30450fa1f9b3560c792459c20ca9198854b06153a1e63053e83434c482176306668243c3dda78c1137082272f183169d0f938599c918315dd0ac985cf43d2560c18b4e833543bda1fd5051a822743e7a0a2733a0c57748e83159b05935ed062daa0b40ada0c5ba42e616b41854e9d50414461deb0f79829ac1ad60c5d043e87ef4fc817541854e93e04ec826e410b8d87c6c13e61df30b3585dac18ba087d3f20c5b341a1a6240b720c2e4cf8821e52bb20c2a74172609430b598317416d60d0d04f9859ac159a6241857b909063bda5980be20c5e0c11ee1f0d31c082a7410d61ef30535835ac18ba087d0b6688fdca0836981057b5810618020c550f7887f54df0317a105a053e06153a0b930fde832cc18ba0d6b0bb587bcc3be6086b0f8d95a02c703668105c950e062d3a0c7b0f938599cfd0235410aee8204c2b2545818f639e6062b361fdaacc0cfd3cd3030d490ef68d0b42e120d09177d830a2fd03169d113f8d504137a1d92bb40c9b842e3956818f2999a063fa60bd304265ea0617260d45294092a0691021f93224054a061726650110c782f4c15261e1b04f9820ac160a1fb6b240c7d143f6d4481a28082a72f1031f450637562062f061e52b440c7d142cdd4881bb009a402e1031f1b0f29542067dde0c9cb040c2e4c17a61fd3052657c062d461712b780c5bcc2be61ef30ef9877ac457a0a22bd80c574c14c62ed0b580c25241a521629052654c062e1a3eef044e50c062de615f30f79877cc3bd61f1b190e8308aca03268911ef5140618ba259f1647835aad2030a9d05c98794c631e1ef306b58fb3c18ba0a931ae88a502ec030a9d058d87c6c3de61df30ef58586c2ed637f1051154806790232910b24508061a86174338008794ad8030c5d04a18794ae803161b048d87bcc3be60d6b058d85fac900321ff06115c006153a0b1b0f8d87bcc3be61deb0bb58bc424fff169d0bc982a0c3d060baf0b1882de25bff081d0b8e4d7fe18ba094306114e7fe18021edb0fdd8f3fa43ff0a9d05c985d0c1a861e5314a08317255ff0c3905cc88bfe17420b409e7fc28e4104209f09a7fc7e6c18f6369c9c7fc5e842be928ff8b4e8f5fc2f2520ff86a48319c6afe3b109bbfc30042f360c3b0b24879243c123a409ebfc2c8c2e461e929abfc35242cce09670fcd8596c3c4e163b044e825a42c91267f8f498564c2e7a1662993fcacfc3ca5227f9aa0828e278ff0d490b928befc15721f7b05cd820ec2c4e3fbf9bc0879225f7f0d490f9485aa43c920c9d1370830ea477f0d490b4e82b742dba1dbf057987ab479021f9b0bcd830ec2c921e49144d8c2fc11b616db0acd8316c3c7609271b31830a2517f166906144c2fe1a921f291a374fcfe180209b117818f6a24e7f159b046d8a26a567f178305114ccfe1a9225ed0b24822a4727e289a929fc2f0413e1393f8bc985b6c7fc20c5b0b998f3425c7f099b0f1d8b8024c7f0c010b4e8236c15b6159b0fcd8266c164e0c7b061c828e42f320b990aee82b64168137df8bcd831ec18720a390bac8855a47bf259f06114f77e144e2701142f4d77e17361d9a92efc359c11ce159b0b2d8236c144e173b12404db7e2f26166505d985ecc12f2089d12d082bea59bf0801049287a8c152608930bfe877f411c608051b3589d7e160a09c10acc4ad7e153a355f05498324c2b4625d09aafc2a743bfa09fd062e4a57e1ace176704738566c3f36165b046d85e6c2e76285a992fc566c3f76369c9e2fc20045ed21e89124785dc46839285f85138249c2b360c5b0f1d85b6c50b5279f862a879b417692b9f851383272673f16250bf248e7e14ea160c9ecfc2b6c48f617910ad84967e153a0b93194f8794c16361f1b0f79877cc2c36176b1e498324a653f0a9d05c98250c19660c5d17d78324a713f1fad05194a27e17261ecb058d8794c3e861da5043c49c7e2f3215dc9d8fc3274113a096d158848c7e17260d6b058d8c33a6a3f0949054e82e4c2c361ef30b058332c3d960d6b058d87a6c18ba1e530ed28258c2b6616391474890b418d21ed0980fc2a4c78b60b049ff7c2e4c3ffe15a305498586c12361ef30ef982c6c2f5617eb0f29885043e86160d05c185f0a7ddf09271a778316c17a216db04d84abbe18f627af0fcd87f4415b609b09a77c289c124e159b062d85b6c136215b10fe8887b26edf16ad180e49dbe10020b930ed182a4c2c361e1b0f79827cc2de60ccb0f658772c1636082b0402834146cd6170504b28794c19e216390fa18deba68df0ca91e79856c270df)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb930bc987ffc869209dd0f9182b4c157e16ad2664831741ad61ef30ef58288c18460cb30f2985e0c2bbe1f0d2e6485efc51fe1667107f87e6c2eda1e27064e57326e2426cc98fa285dba99937f49147f85efcbf6217630af7830fc3e1216490fed8566c3d8e1ded04165fd2618020d4906338259c2b36165b04cd878ec2c761e490b2491644187e1ee338b8857ba86936e490fff85ab4ea924d4984d685afaea930a9d0fff9a0243f7a096306119a526e0123492a4a4c7ffc2c7e172d0f5682f7c2e7e58490f375b9261a9217930fff9c1242b5a1dad06a7858fc2e3a1e270fcd830ec2cce1649342482bbc3e120bdf0f37961242e7e46510ede9e302b0931f4528905a126bf6273510b9f5c1261802169d05c987ffcca121719044c8205c2e9e0841384487a3cbf62676105e78794c3ba66d890b24828ec18b60a7b1b4e5b6261a92618934c487b8c3c9e0d0906148c97c3c756989abd090e44149e1f0d1e5e586261a920ac9051482a3c951257a1046690e4411120a4f0bed85db43e1a21e0a544c2524153a1fbd0f718308c3c9e1deb0ff5921843de60bf30aeb8362c3e56292d066487a945601708985c985e4c190a75090f848793cda12465106718794c3ba673090b2283194d61315d3192f8359ae6130bfb0ffd8566c3f361fdb2b1887922da1351210fa282a3aea1316491b1682512ca130a9d0b4e82e4c3ffe7f51280485afcbf6216ef3204859243fb60a3b0acd8316c13360b27053d9a0243b7a1fbd04b18577418461e530ef582fac3de609f30ee5820ac100a44d0b204c7ffc3e1217df0bb19a0263ffe4809b8909c0263e8a096ea804c2a7417266fb1062e835ac2ed61f6b0f79877cc17e61fcb0695877ac2f1617cb06118790c19660b930bc990bc42c921fdb061d8566c3f361e3b04fd82fec1ace1ee735b09c1c48ca21e5338908774c3e8a15d30fd783524d5e20c6506148307490216af18bc994bc4d5a215d2a978c7db41a1a2ce0a178c352417265e7135b897ec419ae57a10f2990e443ba61ddf0f8688fdcdee20c290f34825a46a9e25a1044e5bdc612920a29185f83324196e1f6f047482d1497416b7185c991944100a1e5338908774c3e8a61712cb8878ec1a76159b0fcd87eec3e4e6c70acb8c30041a921faf38b8c242416126990b0b8c5e6c3f3656310fd7579c63c921fdb061d828ec2b361f9b062d8266c3c760b2706b387b9cd6c20a7b383891944100a6c718b4e82e4c3ca67121226887d142bba0a03061c833643f5d7071afd88335c196e49e105a287dbabf6317453cd05bec618020d49054e85a74172617930ede87ef418461deb05f587bcc13e61dcb0415954c415c61ee30fb18794c147e1dd33658834242e12573121b0879242ba61fdb041d830ec17da159b05cd87e6c13361e3b05938796c3c4e0b410614857742e3a1f9906aa85aa42c416cb1860085a742f2616490fed828ec2b360c5b04cd87b1c164e0d67053d857742ba609032a68828e4ee631f9905a055cc618020d490bc9834242e126a3121b082d042ba6099b0bcd82fb42b361f9b0513834eceda15531840282e4cd0621def3918879242c921f090484828fc19c61e530ee9958c43f366a311340558c62f260d3b068385d9cada215d2b518c300497a20d48b918c30042d3a1fdb051d8566c18b6099b0593829ec2bba0903051c830e43f322900b418c5a741726176304b18794c3ba64ad127e894b442c914fd1860083524aba263d1067782c2412120b4125e8c208415e22a51130758f46180245910b84834ec16821f9b3ae8c20844c1d55d186a485e4c1336179b0acd87e6c3c0e0a27069d85d9c2ba656d1067782fb41a1276d19dae85c72ada30d49048483194185208a9054a5ab4618ca30b8a568c5a743c9252d18fed828ec2b360c5b04cd82c9c14f644d10aee5534617da09d505165134618020903051c830e419321f991b3582d0411b21faebfa8c344cd8a15f519aa0830e2dea3179306838789c2ece0a95177085c72f6a308db131f8566c164e3540b9a8d0d44f18153518f2498d468b221648a1a8c300c2b257d518f49975463de21662b6a8c30041a920c29044482bc417b635df05a0565462d3a1fdb0b1d8566c2cb60b2704b392302fca3169d04cd8296c2b36165b06338229c91814651854e82e4c18ba0d6b05b587bcc13e61deb050d8308c196615e2b628c30041a921fff39b090b843f360adb069d8341c3c4e176704f397f843c9216493b088315c93220d37144d822342dbe45910bef90e44b52216ef05a098e4612126160a1c8c2a74172667610f718794c18ba17831296835aa8b230c0106a485c24e2c16991b0b082d0293230801060083524ac2272912d4882d042e820af10b40830a486021e6904b492042b5231fff05849d8442ddd72918400830041a920a9d05c985e4c3ffe67610f298774c2ba66711062e87ef43dc643010b4085d0416821e090b84830a42fbe0ca904548fb842e39671184008300412920d490bc987ffc1ad6176b047587bcc3be61ff3069585e2c2fe6292d0b4085d0416821e090614828a4195208a9066482a543d4a0a73158085c7412dd7611868694b82ac230c0106a48788416820af10614824241a121e6904b482a7490220c230ef587bcc1ad60c5d0ede9a044cec20ce306775a046f6c20b92a408c2e4c2f261e430659859cc43421e52aff0c58ecdbc2165b04018259c2b2567e186a485e4c3c9216490f7882bc418521e6904b482a542e3a5de18b9985bb2dbc3169d0fed858ec2b36165b05938259c2bba16030ac9527861ad6176b0f79877cc1a561deb0bc58288c18461e43227055b86153a0b1b0f8d87bcc3be61deb0bb58f24c184552e186a48a1f4d58142e18b4e8266c14b6159b0b2d8319c114e345d0ac95138612920d4905c985e4c3ca6292d0ee9820cc2ba617e5055287a942ce60cc9060e8ff72cec316e3057195e82f6c31e530ee990582d6c30a8d12c052d86111a208ab9b0c599cf18208030ac950d8618020d4906b385d9c11ce159b0fcd8596c3fb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef30ef98362c2e56292d0bf253c163ffe1ff52a6c87cfc197e0c570afb8247c10be7c052a02904142dbe0801060085a743b460cf105498586c3de616f32b0285a042bba1e211331984162caa0b40a082c7ffc141a0d370ad8826c417a221ecab02c20041802169d052a858d4117a0cf10b408788416820c510b105f0163ffe0cf90b7c876bc50b60d36aa02c768c180209490b4e87ffc1526161b0f0d8246c3de609f30ef985bcc1b161dcb061582aac3b560d6b058d87a6c10560c6b0f3587bac2e5617ab0bf58332495f21ddd0aee8998c172a7ef9052685eb413521fc1295c82d54124a0b350b365fbe610020c010fff8255418aa0b410b6f878841706168104cc8ba6295f30a9d373c83172a5f3094906a482a743ffe1e710578832a42de21f29321c87cfc197e0c570afb82d3c123e085f0b5f825bc3e8a1da305498586c3c36091b0f79827cc3be616f306c58592c3b960c2b0555876ac3f560d6b058d87a6c105608ab0635879ac3dd6172b0bd585fac199270b90ffa9c1e418ba7339373cde9e4124a2d89121787e0c3e6a0a4cbd3cc2524153a0b930fff82c144c5e08050f5287d8c2fca0b85149682ea42f521e7d063e8a0b42f8615b32c4085832e0f31ddd399c85a74172617930fff94ae415ca096504928794c165e08b328dc834dc2b6208db066d82b6c2b360b9b0fcd82c9c1ace08870ed382b9c3d0e15dd0ae98298c4cc62ed105aa546e610020a9d0fff828342cda084d052685a34127a1f9504f68c96c2d0223bd04028282414d152b98400830043ffe0885058282664100a1681059787a943c4217e505a08a4b455fa0d36b85cc7ffc9e72733905118f9a452820b831ace53ce610027339316c8288c431e3d2f0bc1982043b820854b99cc7ffc19f216f90672876bc165e0d370442832644c1e1f9b3e1c514e6152639d10626564e619320bd8b49cc5d143e8a1faf134087e6ca5e26f50bf1cc252417260bc50fe2821bc3b46301eb31cc5a742f261fd5051a9bb643e7a0b55049c834e42cca7b00be1cc2b6c11f60d07065887ce42cf20a94b21cc30042d3a179306869036455060c9d167082a5416820a270b1387e6ca9b216d50acd82e6c190e1e870f9382e9c2c921fd5051a879ec15f60c0704a38359c15ce09a10f9e9bb6416aa15dd0531824e453422ed10ae95476618464159126c877aafdb3420105c957b66a5e215d2b76cc5a743faa0a350f9e857745342097d2e6c56b661206358cb56cc5e4c3c4e1767197085c72c5b36501389050b663c6616ecbe6cc22242c915cd9860082c2417420d790f3255366f1b21792b26cc5efc40de176ebc6cc7f6c187627410acd87e6c14e60d671e1b503661a920d070b8387e6c2cb60c3b06938fefaceb30d49045487aa46e055b5985d18e27ad6b30c010f24859248b226d512eac826841af15d59860082e8411114d5986a4820741a1a089d05138789c2b361f9b04a3830ec3bea16690b2450566184615b31e0e877aadcb30c6d0519539662d3a0b930bc987ffc3cc61ec52b709bda419ba16dd0f698795c2cba0b53045f9a86413de5fb133b0876fc3ca61ead057991264c9320d493f4c87e6c1a761e273ccc830a4b33216490fed820ec2c76159b05cd8596c3d8e1da704b387a4c2cc65599041f90e4413be1e6d16ff556662fda082d0b2685c72f33317250b97566661a920d0904b4820fc113a439120ccc7c3413bd7e998600835242f360c3b05d38599c3c9216490f49975441152166305a08ddfc2e120c29041f878ec8722159b04ef8289c54816499b98c82a5289330c0106a48781c120e0d070acd82e6c3f36099b0f1d8769c187616670f24859243d265d5105a087824185216f10b315cc66153a0aa5308c83174af420d6b0bb590e443de61df304ef834ac2f160d6f15808a4b42e6e0c8d11df58466153a1fbd0611877ac3fd61ef305f98362c3e560d6f15808a4b4f7d16a1986a482a74190a16ad3cf48344c15e646510fde859f418461deb0f798362c3d9653e90fcd834ec1a0e6be9054a82a9410ca1fa5061482ebc14520c791b6083344f7d317372df4c5c34477d6be98ff2912a412126de8a9f4c30ec174e166713409f5443c916de986a4834ec3c4e0c290f5483434193979e98edf9c3a4e3d21fe528745c7a61a920a9d3fb487ef42cfa17630611820fc3bd61f090f79859241b161ecb0fed830ec2b361f9b0f1d8341c152a0aa5043287e9418520baf0514831e46d820cd10b9b82a34790170e9850a943a6fed217633254820fafed371212fb4c7d141add6f69b6e482854122a40293db459da63c926aa90b245eda61a9217930fff9c5a43b5a0bad0b1f9252415e6173f2fd882bbcd2d2176305ef87c242c92458104165a5a6e2421f450f375c5a61802169d0fff929a42e3208990ba782bcc64020bcf05b397ec417361e8f0bfd8591294d30a9d05c99f4a4a5520af30fb98c8041ace0b670bb38239c2b360b9b0fcd8596c3fb6177b0bfd87e9c2f3615fb0b9d879242c921e7122c89aaa48d520a3f0ef78335ccec243910f718794c3bbe0c5d06b585dac3de61df30fe5834ac3bd6178b05118260c17a60833065787dbc168a0885058283264150a1eb90bf287e44525a0cb6a354d7ec49552176306775aaa6b6520d48a554dc4843e8a4428a954c7ffce15216bf2fd885bbc90121fff0bb185f7cc9531f092254c59243fb6159b04fd82fec617170a98bc9823cc2ee615d306b385d9c2b361f9b0fed87eec2f361f27359485922b653639113405aca63ffe0b2f0600889fc6a822afea194c8bfc18717d298fff934a42d5a4d48a694c2a741a265fb1389487ef412c60c230b5687ffcd2917129854e82e4c3ffe0c5d3890835ac16d61f450f79827cc3bd60a1b0611832cc3bc608cd04b787dcc64020b670bb382e6c3f3617fb0fd385e6c2bf644298fd783004180a1fcf13c78a44c11b23c6305a0500a62d3a17930fff8228c157e0af30bdf97ec42bde73c90b96830fcb092176eb9e4d73242ec60c3f0f84859246c5a1e44b6e4c2a742d3a) (ReplayFast.packedGroup 6 0xb993e1c536d62f260af10f2487f6c10760a3b0acd82e6c18b60c070ba387b1c11760ac70573829ec130e6ab50f3287ecc14e60d8d0f469f8d2d56b17930b328574ce96a64d52bea50ad61a0e5b150fcd82bc418761e48ba5ac5e4c3ffe0aa52f1a82bc43c921fdb041d8566c17360c070ba387b1c11761f7b0f46924d43b5e16650ae98774ca66a16df067683144135153358fff82cbc2f261fff0428826a41a661eb904b7832643b466a950bca82e0cc92949358bc9826e43cca1fb305399f8d619aa17ccaf1ac5e4c8e2a48550ae997d549f296635a2c8879228c6b0d0d177d5e8d617261e5316748f23a946b1ea305195c8d62c921fdb041d830ec1476159b05cd87e6c18b61e7b057d8301c2e8e1ec70bd38796c11761f7b056382b9c1a0e0a7b04c398f54152977d5a8ec82e4aafab0c010b4e85e4c2ba64f950476826a4d72a17c117e658f56dbaa0cd50616836343d196dd58bc987ecc2ba65f550578993543d1a5cd504d4834cc19aa0c010b4e87f34a5aa15dd0609835f43efa0cfd0f32830d4146a0a2106ba87ae412720d78a96ac5a741aaa1621045e830d2b9ab0c010be08c8c417b208450b09593562d3a08ed35ca825542bba1ed537ca5c3561ace43610acd85c24feab1fdb0b2457d561802169d312a859243fb6083b051d8566c17360c5b04cd8256c180e17470f6385e9c158e098705a08275482aa1fcd0f4685bc411da6b950aee8304c19fa42e50f32505562d3a5a550f328304c108a15dd0430835d43faa1f3d051a569562d3a1fa505188584c19fa0860b12ac30042e121f0905a08266c3b36159b05cd87eec140e1fa70f3296a542c25485586008339c15ce159b05cd8266c10763d80b7cac35f418694f95860090e542c921fdb0acd8266ce72a0b40b5cac84c43f461f4cb9cac27541b1a5c14b1cac2c341a6d43958600835242d3a17930b8487c241682436104cd8766c2ba6159b05cd87f6c3f760ce70503879243cca0ca92d4a8577412060a390b5e826f43e655a958fac89e02d52b0b932c4a87c4c2c36091b0f79877cc163670950bf58794c2d660c22b24ac288c53523a9905f55625617260b632b708794ae12b0a9d05c9835ac16361e9b062e8794c128615b32fc299d843bdd47158bc987ecce6295b1586008781c77020d06b98ac30042f2669150b2487f6c1876159b0fcd8266c3d8e0d0705a082a5414e626e8b48ac30042e120b412cd083354180217932e0a8566c3fb61e070b2482a542e120a7305a09a8563b36085b2cd082e6c18b609c704638c272b82b0c0104cd85d1c3d8e0b410f4685c2418597815859387c9c114e159b0fcd8596c3fb60d3b052d94d42bfcb0b8537f2c8b742e354fe5854e82e4c18560b1b0f4d82e143ca60c7d0ad952f965fba0a9cb9f2c30041682726123b250f963f362680bef2c200458fa1681054c85762ebcb64c52af2dfd941a1a64e4a2f2cfd842d3979e584cd8296c2b36165b0fdd8319ce6c961e5860082d0457520888af72c252417260d8b0655829ac16361e9b06648794c3d4a09ed0ad987b342e8608d4a172c2f5458f57ce586008216c14f60b41056c830e2a9cb1f9b3b08593961a9240d9054a953643c920ca9167087e6cc1cb0c7b0f9399292fecb53652fb2c2a54decb1e0706838566c3f360b272a5251d9613360a5b0acd8596c3f767365845398b12a6cb0c0106a49db1415e20ca90b7897194164e17270f938229c2b360b9b0fcd8596c3fb60c6706a38209c3f4e0d3b0bc38296c2c920b410bd0916441612169d0bc99f1943f660913050e87df485497c6586818564ab8cb179339128254c914a55a537d25919618020c670b338259c2b361f9b0b2d8266c15b6163b05a08e54419616fa59aa0830042b260c670f338259c2b360c5b0b2d8266c3bb61e3b053d858ec16821649058491644bab20c38aad2c30042d3a08130ff1823f43efa4ea505a08266c3b36159b05cd87f6c17b67cd8a752d52943f36178705a38309c143a42a53552c59241476163b062d8596ce58942a58600826842fea0bf50f06834d2e94b44a505c95529618f664a58b3398b12894b15f32180877cc2e867080a452c5a742bba17a3249290c9449421f33114e8339c15ce16e70acd82e6c3f361e3b0bd3820ec4d02164922c88244a864b0c0106338259c2b36165b04cd85e9c2c760b410b2485c2416120912a492c30042d3a78c12ca89f9443d261f9b0b2482d043cce16e70bd08316c42621f3304c382cf418697225860085a742f2677c5063987eccc78a1649217082d04174217a12012857742c0615930f338316c14f60c38a012c200c2b2616fd06338566c194d77c58b4e85e4c2ba65dc506b385d9c14ba159b0fcd8569c7dc563c58b1d9d3142cb60966aee2c30042f2615d306b382d9c2ece159b05cd87e6c3fb61fa70bcd89a04f182164928e08244abd8b0c5b04c3828d29d8b0c5b04c35db163c9256c58fed828ec2c76159b062d8596c164e72c5853d8259cc58b169d1aa09fa042b260c39067e85772e98b17930fd98dc82c98b1fff297c879243fb6083b061d828ec2b360b9b0fcd8316c13361e3b05938359c3cb608bb0fbd8221c15b60d07053d8261c152a6145302287d1412de17450fa2965142f261f6d0ae9831943f5d594584d49a4e41802169d0be08ef32c28b0801054e87ffc848a16190f0c824641a321fe7055b8263c169e1f4f0b678580410ba21f70ee7509163ffe60453fc29d1149e0a096eba22c7ffc908954458b4e85e4c13860ab90f9c834cc41054845a3c2825bae08b161705c88579ac08b1fff0b5f9fe161a1a54d8afc2c2a7417260d6b058d87a6c40920c5ca3c2c5e4c3ffe1f3f065f857dc123e085f24c2833e42df21daf0597834dc2cca0b9106588574c13521679069982ae2930b0a9d0bc987ffcb10a161b048d87bcc3be60d6b0bf58288c18465c850f4e82e0c910216df0597822cc2ca215d33e42c33b413515c858bc987ffcc5b226210ee98c7843b5d44858f518568cc5b1588585498324c2b464e58b842c586c1236))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cb7307256a7646ba304f1ac098392e53b29bd1f8e9fab2c53b0a23061185e0cfdb15c9d8546828dad93b4d2d061c532762eb21f59229655276446e1792b24ecc2fc4bd9449d86a4834ec3df60c29053285f4416f1509d86338259c2b36165b04cd878ec2c765350bb8ec296c53da15dcb38ec5d042d01471d86c5990743de60b83159b52c7615e632010faf8359ce1aa159b0fed879243ce2734cba8ec268471fd551d8f1d834ec2b361f9b0fdd8319cbc39491da4ba9fbb2e23b170d1cd7544761a92377f0b78830a2fc3b0c7b2f0ec7c9cc5896e1d8f85897743fe60943040d8308a8c3b0a9d069587cac3de60bf306b587fac6bfd621dab6298fb42c917c1d8ef58206c3de61ff30b0587c2ca039641d854e8362c2f161ef30ef9877ac2ed635fea80ec200411621731049082742bfdb16e905445bfb6134a0984a7f6c7e94148977ed861d87a1cf0d967ed86a485e4c1a761e270bb3830a46a5a171ca9f6c7db4185163ed86a48242454a24380aef6dfbb411f20cf90b7c82edc2dae49ed31269c0b2b3db1fa53aa696d3293db32010b868a57aa3db15dd30f6c29542c6941ed868691eb2fddb169d3676879cc112a32012b508359c2ece1ddd0acd87e6c3fb61fbb0bcd87c9c3c9215dd122089e02d9db78ed22768243c16e65f6d2b50513b61a1a746cbc76c7774c2da0d0d3076523b617420c38b876c230c2da20c78b076c30449eda1f9b3eb657db63bf215b6b7b6c78ec8b214f6d869d8789c2ece2ce1044e85eb4d8da08f705c185e543f1a086b178e831aafadb0c010b4e85e6c18f61e870f93857744cc60a03051a8575415fa0b410510820e2c2db1ff506089d1b4121e0b733d3687e6c3d0e64813756946b2f4db0d3b0f1385d9c59c2089d3636823dc141a16d70bfc9ad82d8db0d49265685e4ae8db0c1123d6551b618521e0905a0511b62baa0b40bc36de6b43c9216490b789c732e0db6b2d0ec9541b61a921793069d8789c2ece2ce1044e825b41ada54acb3d6de6b48f5b0d49143e8a6f4fd5a1e490b2487e6c1a761e27167082274db5b0ca926d6c25a4185175ad8f6a82754cb5b15dd06aa82d02f35b49ad0600566b6113a176d1a06526b619c21de105a0546b6134664ad0549506b63f367ead8f938599cde596ead8b4e82e542f2a2663047b85774f55b0d490bc982c9c3e4e159b0fcd8289c1a761767167082274995b176d05b6952b665c20c28b256ce744405944adb596828d2f15b15dd06aa9ed02d15b0c011f6e9c2b63ec209e105a0582b6153216990b408796418b96f2d8b4e9acb4e6c2572d8ec9828d42c6a08fd0f5e85772d65b345d0b4e52cb6153a0c93054985d8c51e1432d8aee85e8c2ba55d2d8b748b8c43d114d2d860085a7419b208d92296ddcc42bb9792dbe7285772b25b708504495a4b61a920a650fd2830a43c76159b0fed87924f29a1648a716c2e4c3bd60beb0f79827cc1636169b0f2985e0c9469722d972083002a45b1eef11f187f7a845b1e530bc187a8c53c96c2dbde682002985b0b9305498324c56be1ea33c16c358c71d1582d869082c841709482d8bc198b62e05b0d4905469ad844bda52010fcd85e6c1876289b199f8236c5dc63b10bde6c9d7c1a095bcd8b4e831ec3e4e260f2d4a89c7ac79b0d0d198887e6c2f360c3b064387a1c3e4e08670f2485924e39a46cd2fa6527363c5a3a92b8e6c30041a921ef11bbf82d04185217a10f1d87f542b361e4d15cf51b3618020d49212088fdc1852676904b4879a43c122ee3044e82d04144e162705e0830846da2159b05cd8c58c3faa1e13062387ed4486217751aa757d36180275d127a6c30042d3a0b410bd097dd28e9b1e5305b187c4ab69b0d49048487e944651734d840082a743d2a09950ecf829bc3b461e2d229c5d5361a92090905ac8fc3c1851794d86008352418521e3b049d8566c17361edb05ed827c43d020888a726c5e0c1465764d8b4f8287c16e61e2d3f1c5e93619720ca4ad26c2994103a0a950b8e977842f25624d86a482b2414525ff505b987d942dca15e50ef299634809a0c3b0fcd8341c1a1a67592a6c82a52809b0c0106a485a743c9216490578832a42de20d0d126e8b38416821f9b0bd087a1c3e4e58f5051a87f5414aa358ca6c6c5a74167a16bd051c596361a921fff0f9f832fc18ae15f705a78247c10be16bf190e82c6c2e361f1b0f79827cc3be6174b0fe582d2c145615f30bb5825bced8a1e710578822a43e526f65054a98834d54a0801060085e4c3ffe15f13a869a0341a6e646526868236c15b6159b0fcd8266c3c7617a713409cd84168245910fd9878841226168122f282a6419460884a686c2c342b61750d860085e4c3ffe73e5068187884174217090584830e42dde1fbb053d8566c18b60c070bd38799c2b261e630fd982e143cca091304dc876f412b1620d860082c9c114e159b0b2d87f6c3f760a5b0b2482d0417420d03061c5a036153a7de534308b1f43cb215d90b4c83172bfeb0d490bc9957d411521ea90b92822943c921fdb061d8566c3f360d670f13977d42ba57df58446856c2bbeb1fff059787fb42e3975f5933f85a72abeb75e52af29f9d4a2ea0d49277a832a43c921fdb061d8566c3f360d6706839abd29deb0d0d206c83274152a0a270acd8359c95e96af5854a92bd618020d493fc2879242c920af1065485bc4aaea61e50bd082684d1e944f5866b878b4172d58f5a87a85a72d1eb169d3bba83434a1eb2ce10fcd8321c3d0e5f75851a87f543e7a0b54bbbac7c3459c20c9d0fcd8289c2c4e0c870f4387c9c174e159b05cd879ec15f60c0704a382b9ccc7155758bc989a0418ca1f9b2f6c565d62b7e1e2d0fef525d6121e1e2d057b545d63ffe16bf0f1685f7afceb1fff3c0a9c354e46a17090f8490ad4152a46350f9f832fc169e091f042f85afc2dde17452f1a85a743ffe0af10f2487f6c10760c3b051d8566c17361f9b062d8796c15b6098725da936d43fea41050b6f8595418a226630b1a8b24c2c414bb58fff833e42df21daf0597834dc10a2) (ReplayFast.packedGroup 6 0xb3f056f87c342b8a0d1d05139350c3c4d7e23840c9b88abc471f2722015b88ef8464e2386008352412820d410638829c43b92080f0f07833dc3e1a15c5143e83122f8470c0106a497f0c2c821e410be48765c1aae08d70f869a08e2b8a0c113f4e95c0aa0470cb90fda833ec2cb61e46afe1c30042d3a43c30aca87654103e095f0baf8567c3e1a45fd39e1c7e6c3d0e0d030bea50f0e2d3a17932f61827742da615df0f868571451fe0c670b338566c3f36099b0f139e6b4193a176d107f57b0e2d3a179330618320c3d0609d30b2e82d4c13be1f0d2561c571418220d0333819130c2e5d7cc3a762828eab9872a8305a085b54146a15f51c9682a1a89871df91e3f883fc3b2642430b3187e6c174d60c386a485e4cd6860825061285e3c183e1f0d0ae29750c152a5b438efc830bad687534325a1c3434e68715c53a3654d0e149e1f0d0ae28304479795d438f038341c9a87159b0fcd8266cf35a5702a2a1c304413f25f64aca1d53948d3969438400825242ed608eb0ef987fcc2f1617f33721c33245e821680bb21c35ac2ed608eb0f79877cc3fe60c8b0bc585fcc97795243b3819820c84870d49069d8789c193a089d0bb6830a441fe09690ec9859242cc6083b05cd8769aa0870c010b4e830ec2f760c7b0f938599cfc3a78c10b24857743b2609f904de820e417425383862285b62c7071fff34c1828641b1e0b4f046787b3c189e1f0d0b56830443d8a6282b4c1c7ffc850676831aaf82f3c3b7e1e9f0b5f85efc95061ddebb41c7ffc109e1fef042f8597c1abe099f2541c7b143e1a0c113141d120c960542838fff9b20c2d5a085eb641c7ffc6abe16ad0b5f5520e53ee0892b241c5c548907089519008359c2ece48838acd87e6c150e4afcb041c7e6c174e16672e8157c0e1a920d3b0f13966b4193957038f439fab2ce071e6d062a832742c6a3fed0f1352c0e3e1a7aad22fe9040c3f361e8734015740e2cc61d92b681c79b418aa0b4cba81c5e4c11e617730ae95140e18ea490304238bfd464014903864e8898418e951039dea82a22c20772fd2081c5e6c40721f9b069d85d9cd8da2ce0ab01c2e4c3bd617eb0f79877cc1636091b23a65c80e2d8a6768a901da00cc407169d0f36831543faa2663066a85774131a173d05a65100e2d3a72fd2d6c9a00e1802169d0b1a828d414aa16553ffed11b42bb95ffd86a485e6c40721f9b040e834ecf9fa52f1061456ff61a9279ad0bcd880e43f361fed040e933f2fbfb1f9b2efec5e6ce5f96dfd86c58ae3c3de6318eaafec35241a7668bca2fec34ec3c4e17672ace8b38293fb170d28405c7f685fa5efca8fec2a34c93a702ca0fedc2b418017efd9d498288abdfb16ad2b7e5bbf6172617e51e928f742adfb0d0d3a7e9cbf4f5fb5cfd2d7ec7e6cd5fb1e87257edbb744c1d72fd860082b8417c20b40a17ec77e4145d7cfd9e8e85e4ab9fb1e271ffa9e3f299fb0d3b28ce5d3f62f3620390fcd87fb4f1fb549d1988563f610323edd33d6523f62b361f9b0f1d983f6187677bca07ec200412921f31045882a442d2225bcabbec2524418237a104585edf62e6e0a8d11df5adf612921e1b17b4827cc3c522508a1bec5e6c609e74bcaebeded447e7e09b10fe88abf2aafb1df90417595f63e8a086ea2beccc746401797da11682e4ab2fb08db056d8566c3f361e3b061d96e7282fb097d061c5f9f62c72289eaf3ec2e642b221eb8a73ec30041a9215b104d88574413420c290f9487e2294fb08c1066082212a4fb0c01264e85a7284fb5c7d05575f1f61706482cae3ec30bc1802170d0418826c411b60cdb0acd82e6c13360afb0fbd879e4df7a407d8bac82d02ff7b09c326c68590adf7b0b990ac887ce2ef7b0cad2dce55ef69b7a1ed6b3dec5cbc8f7b08fb224e85c9417220ab8a5dec7a24877a0988a9dec2d649fd963bd8bf09ae72877b080104a4835c42ee23788a6dec5f84ad8a0c48aaded1a74f3ca551d34de5e6f63dea25a104a35a6f6deca1f9b0be38789c18020d49165b9eaf4c49a164933f0951b2ad7b0c710f2459af6e94a0d8337805eaf63d5a56c4ad5edbc042f060b930af992f9486021df304a19c202b97b0a2305c185e0cd80174bd860085e6c18f61f2705a082e6444fd68bdb56c830a2917b080104a487ffc3e0208810508858443c2208c905f38205c3e2e16970fcb8315c3cae1757050082404827a08f9067c85be4122e16170af38306410221ec512f496f343f360adb123d9c1142b61613dbb4098392827b1ed9040c83044f87a1e7305b982f94643a0cd7058d827143de6090b0b988579c2ff2170d25ce5f0f62d5a6c3cae1ec77e42c2d6c3da76e990f415e609c520f6590f619ae79dd372e8579c8fba0d610f628202c18166b9d0f79877cc13f20d6b058d85fac41420916a3eec5ba42e62090b058587c2c733a1ef30ef987fcc1ad609eb058d8246c10360c231050887fce0b979dd8b8a8225464020d670bb38566c3f360a87130783434ddbb7f5d0b4e53b762d3a765d2aae828542e2a089519008359c16ce17670fb38239c2b360b9b0fcd8316c2cb61fdb054382f6c2df6179b130782dec2e764f5d13308579c4bd27f5dbeb68240c2b7a1634a7aec352412161f0b0f7987fcc1ad60b1b040d8308c41421e43048b96f341272164933b482de42cd26b58aaaedb9742bce2661048587c2c3de61ff306b582c6c103620a1048b827e49cb96e5d8bfc939763d8a6b9cbb2ec2bcc138a4a5d13308579c2ff225e939ce5297612161f0b0f7987fcc1ad60b1b040d88284122e09f93072834343f363311394e95272d0bb1783370e8794ae0bb0a9d05c9833149f3a0c5d0fde8250ccb394f9d854e82e4c3d3a0c3d0661832cc3e255b9da88e87922d73b624d31e652e76155a739db4568a6f4835a3c80a1cec30042ece295f0fcd827843ec22da8aacedb1b41139659d8f2982f4c3e25799d8acd8211c3f69699d844e87fb4103a519daa4e830a2c33b1593274e8764afd3b1f9b0f1385d9c63ed4e9d8b4e85e4c2fc61fe3219651a762f36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15eb0bb58326c18460a2310ff9cdcabf17169d0bc98a4b491e60c83054185a0c3d061ed30b2e82d7416a608d304ef82ebc3d8a09f939458266c3b36179b0acd82e6c3f361fdb0b7d87e9c1a7616490f249ba2c142a0a6515415ba2e1a920b7904bc8d16c2cd20b5936a88584c19aa1ded350a5ca2ee616081b0ff987c2cee160a152385830043fb6083b0acd82e6c15f60c4705bc825e416a215a10b9882d04112216550fda5bc2e2c9269f30f245dc2ed6161f9b061d91c2e2c921e4934f992c2ad6175f032585d2734107d730b86a48288cb4161fdb041d830ec2b360b9b0fcd878ec15f60c470f139642efc160c9d044e85db418520b6906b482de2fc170c01050a82de412f215a105a0859543f6a0a510b975682e153a0b930b248792495e60a15377987e6c3d0e0ba704339810410c669f3041f8284c3c5a0a7f28908324c3cfe161b0f0d85ffc3de609f3066582aac3dd61e390f1a87efc10fe097f06bf82dfc2efe1f7f047f833fc15fe16ff0f7f827fc2bfe1dff05ff859fc187a3428b4f9c30042e12459105a0878ec2caa0bc13cce57bce3bda7e34b779c35241a761efb22c882de468b609790b3482d64daa14af386a4933cc3f360d3b0f1383274113a176d26d6533ce3d0e786d26ac85cbc5f063c7f058485c24f29948f3a7b982b7c3d5e1ec504fc9fdce89066b9cafb9c35ac163621fea7b9c35242f261ec52631856b43b5a15af058e827e4c1257373a7ce87e0c18ba0bd30fde87c4abae71ec1045085a029ae709b920b982c0c12ae1ff7066785c7c3cbe1e3f0f5f87b7c3e1a4312a0b9dc9cc11be173f056b8343c179e1dbf0f4f85efc3bbe1f0d20819e6b494c5727386008352416e6486322318a4b4ac660c613a3183434eb660a410b20879042f921fc90ecb8355c11ae09810f648785c3d8a1df92dd995ece3f3667b38f1385d9c640231f6add9c5a742bb60c3b0f4387c9c4c1e1e490bcc827c42bba0c5513315d6ce2d3a17933f199a6cc3dba0cd329195a6ce1802169d2759856543b2a081f0fcf8257cdcc6159ea759c25241a92169d0bc9948cc2dba0c83054185a0c3d061ed304e98277c2e5e1ec50efc97ccc3f360d3b047d82d1cd2660801044887d0415725aa3048a878849ab22c42af99c20041802179b0aed830ec3d0e16490f24981049a661731044887d04b5461e2105a08595410425022a699c252419a21f51066496a8c1452174104f85a4ce2e620b510668877d41992081d1fee5f8ce18020d410407833dc3e1a5232ab19c25243e6220c10fa883324d2862f411aaf88be2a4670c0106a485e4c18c245d30638829c42ce21dc905e48783c19ee1db7042487b143bf21fdb061d89d046e06159b0fcd8587416da0bfb06b38341c2ba6087705f6829cc2f661f450ed185bdc3c8a0a950f16829dc2c4a16a50471964b28ba70c010b4e85e4ce92609dd059185c8c15a616d30bae87d4c2bbe08af0f62877e4eea61f9b0bcd8576c187617bb063d87a1c2c921e4921c9981042ede40d30f4085c24161209f1061f857bc14521e2d0b528238c424664d8a069c300416822c630410824247e05775386a48270c1a760d7b047d82d1c3c4e09a7069c87b0c82a60c9d044e97c0c2eda0c3f0614878b42b5209690b24828ec18b6176f04c387d14872638e2a0a9c200418020a15048a9be4c2e6208910fa082ae43e725aa304c18326417321e21059085dbc1682099b0acd87f6c150e1e4921c9879c414461deb05f587bcc13e60ccb0f658772c1056163916805be4e12920d4905a88334419920a2906148f3b412d20b1d0efa856d4136a0ab8a1c9c300412921efd1aaf828d42c6a0d6b05b585dac3ed60c550b2a87bcc13e61df305f987f2c13960acb0be5858e42daa0b4104cd8566c3fb61fbb0f24830e414721e711cff831641932176f1680828a464c5749386a485e4c812615ad0ed68353c1a5e0b1d0f62877e4c1275afd0f135024ece26178f052785c3c9a261ec50efc8d3face277313060f878bc3d8a44830efc9ebf2e62769e319109d44c8627410326899744e3f361e872f115344e2ece7a62ba89c20041a92179304128289413920c2f0f62877e4d5fa1f9b047d9904c2e6208910fa082ae43e72168104c18326416420a230637877ac17d61ef304f98772c54fa3faf041585a94765e366ab209c20042d3a1f510b4085d04d7c6576305018240c2bba0b2704538566c2cb61edb0fed8296c2c921e493020827c2d7c70c010b4e82a1c130e0d870acd8316c2cb6099b0593828ec2cf60b410b2482e84b5b20c38b4f1c200418021efd0efe8d57c1ad60b6b0bb587dac11d61ef304f9877cc17e61ff305058792c3f9609cb056585f2c2fe616393cb1830bc3d8a1df931b187d442d0217412bb182a1c130e0d870acd8316c2cb6099b051d859ec168248ed0b2455d8e1802169d051a858d42daa0ad5052a9dc741681536394f68296ac6c7080104a485cc43e8216810f4885664164216291680831baf2c74b0320818c8041ace17670acd87e6c150e1f2734015798e10326e638fea82a1c3d0e159b0fcd8359cf4c7320122fe5698e3c764883069d5298e2e7e0ad7068782f3c3b7e1e9f0bdf9768c3bbd4c63a0819568ae8c72c7d0bf98e1f47d4144638485880c43de60d6b1aaf5218e2f1669a31d505418e2f26178f06a78573cd6115fa386a485e4c2b5a1dad06a7824fc167e0adf0b8e87c34144e1e270acd87e6c13360b272cd15768e10321f0d208187b14ab47448322fe9eab43f3659a38f439100ad3472d311aaf5268e15e67d233f115468e1a1a61a38b4e85e4cc9460c830f418355c101e165d05a98277c10324ac2ad51c20042d023cdd06b05ca8e1336179b0acd87e6c144e0d3b1e605b28e6982089ca651c300416a24d592e615928e1802169d2d91856543b2a09970fbb8567c103245fd0fcd87a1c18221fd4a791c251c1a8e159b05cd8289c16ce31f6ad91c20649c46534331915cc8e1af20c150fbc58c8ee68668230ecb5f48e1a9217930ad6876b410ae09f706a787e7c127e) (ReplayFast.packedGroup 6 0xc8504025a3ee3fd2567b1ecf5c3ee182260faa87dd040c83f960fb860083524baf6467b0638829c43b920bc904078783c2dee1e2d3f7e9f1f419ee081933d987e6c18760848aebdc30041a9216410f2085f243f920d57046b85e5c3c5a7efd0f0b9dc6cf8fa2be30ecb8345c3df2081933d9959ee3f36667b8f6296f328cf7687b15f19dc6c3c5a1e4f05cf820fc17be0c3f0b0f82064f4361df904975d1ee2ff27a1aaa3dc5c54640225ed0b2489cfc1acd687b860085a74f77615950eca8207c3f3e095f0baf82e7c3c5a7efd3e3e9798c2b3d7bbbb1dd8793c3c5a7efd3e3e82064f1d563bbaf5d87c541a2a69bb040082524176208710b3b87bdc2fee0a0f248e5a6eea3761e2d04fc826baa377771b36fe940ecd1763e5caf5dc2064b5756ebb86a485e4c1a761e271c60856b43b5a0d1cad5dc35242f2650bb0612828942cee161f0557878b4939a7efd36fe8308cf8fa1e43385d820dcd177292d0f6c97daae177083116f1542ee2f26643b05698283c2f5e0c3f0f1692734fdfa512104579dc6cdbfa0c2304c19f1f42c361e430aef87bcc1a960c2b261d8f77c10623d9f04d887e6c11b60cdb0aed830ec2b360b9b0f1d87dec3db2232f3d1d857baec770c010b1a828d42caa7b40bd1dc35243d8a661b0f24857c4cb960ac904b4827c4113a09152f3e530ee116e292d0f6c9686ac877703b05ef878b4fdfa7c7d30ed82b7ae07747db3d0d540ee153a0b930b0d8246c3de61df306b582c6c2fd65cbd061151f6e107e1e2d3f7e9f1f4c3b609deb9edc5bd41aa21fc10fea50f6e1802169d0b1a9d6b414694ddb8fea829542bba0d7d2f795176e3c922cd10bc88764413e149db85fc85cbae3b7676904899d7d2c3b76adb2dad85e4cca361ed3058f826fcf6b60d45040c83524bed2759ab56dc5a742f2608f9067c85be4ca360baf0b9785cdc19060a830f4187b4c8f7a1f91060c87e6cfbea179b046d8336c2b360b9b057d87dec157209150ff285c944c220b78bdadd0d6cb6b71f15044a834543bf25fa30b979318a86b7169d0bc99946c16060c83054185a0c3d061ed30f2b85fdc119e165f0b2e82d7416a608d3040c87b14ecb60b732ecd5d96edb365d9b06899ce6c2e6e679b05d78af8cc8b6099b0bcd8566c3f3608db0fed834ec2b624e7d1c375916ed0b66f0b041f878b4ee35685b8600835243fb60c3b0acd87e6c3c760adb0ad8826c4ef3717910ec88b802cf3709b91ecf87e6c2f360c3b23859cc2ae7374d73312582ebc525a4deb390d5766e93461dbeb6cdc35249d36759b8edf82bcc1a06499b0fcd834ec3c4e3cc0a4cdc30042f360c7b0f43830e4146a16350fd0984129d37629b0bcd87e6c125a6c9b36fe8af8c72e20baf378d8f67c2e6d629ba64d8af8cd9357c9b84d89726e3b420b40b64dc24b4ee354c9b86a49892c175e3971378d85cdc4d1e285f046d8336c2b360b9b0f1d82bec188e590ab78dc24b48e36771b854995c6e2d4609a3316c51c6e2c36091b368d87bcc3be61f7105b885bcc161623bd171887cc2da37161b17b49d46e3de616f317185946e1a921793370d856b43b5a411b2fd182c742e2a6092a08dc3254162a6093068e5b86eac360b152d318e302ac37746b0b4e5986e10321ec50b245e86e3d8a7f72ad0dd9face03672eb390dc5a742f264f7304fc87b1419060a830b4187a0c3da6165d05ae82d4c11a616491b809ca2ae037169d0bc985c8c3e4608a3056985ebc13f21ec53c6599eaacfd7169d0bc99b7ac164617230f918228c15a617af04fc87b14f19678aab6f5dcbac9bd7169d0bc993dcc13f21ec5054187a0c3da60b5d046994bac13361d9b0bcd8566c17361f9b0fed8289c2df61fa7069d8792494960a1537455cbae175e4f72a975c5a742f264f73064182a0c2d061e830b2e82d7416a608d339455e3ae2f1e0d4f05678573c149e088f268987b1413f234feafb5c35242d3a1793363582094184a0a250f8f82a7c183e0aaf0f62827e4d5fa1f9b047d87bec94d616490f249f9ac13360a5b0acd8596c3f760a87045396a542bba090330f65f9ae8cd6161f06009273418461e431a2d969aa8cd70c010b84969ae168222630617529ae3fb60a3b0acd8316c13360b2704c39100ad8d7586b059f97e2ae8d74d133cb187e6c140609031be6561ae2d3a17932fc582c8c2e461f2304518577c2f5e1ec504fc9e32cf15667ab8b2487f6c10760c3b0acd82e6c3f36095b0f1d87dec188e1e273ad59f32c187d75ab860083524939a1e2d05119448413060c930b0d8786c123674010f79827cc3be6160b0455831ac161608af0bb78768cec9615a9061485c942eda16510f5c82c7410ea0b99067a82dd41682175904305e2ae1a9215f12165830fcb4561fdb041d830ec2b360b9b0fcd878ec17f608bb05638789cda0649cd0f168308c1446512106498586c3c36091b3a0087bcc13e61df30b058352c185608ab063582c2c115e176f0ed19d92c2b520c290b9285db42ca20c9d04d482854751e4bcaad15c30043c921e713965927343c5a0c230511944841926161b0f0d8246ce8021ef304f9877cc2c160d4b0ee5830ac1296082b0455831ac16167ecb25e58321416123b2f05a085d045d26176ea5e5c57bccb961e3b049d8566c17360a27356582854f29a176d064e5972e12920d49054e830a4daa20a290f10833243d4a251305c25fb2e2b52764b224285dba9d97751d06005db2e1a92093b0623830a4f597176d0f94821d2d5970bdb0b7d9ed2ae597604136818e6842d0d42cba6659f32e3fb6159b0f6397bca99971e4922c8824ec173609c72f795e32e13361d9b0acd82e6c3fb60a2705ed85bec2ff609c70b249292c142a3a8f0af797bccf6970b93061f927343c5a08e311f18308c1446161b0f0d8246ce8021e430f79827cc3be6345b0b05830ac163608ab063582c2c111233130ad487acc4ce2764b84a482a741992501d06489ac04147a0854a525c3524113a096915415892e153a0b9306c582e2c2f16084b0f79827cc3be61ff30b75877ac2c36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d7860685b4440621f30b7abc30042d3a15950eca87f52ceaf16353f4b828d2f6af0a5b165e88d72d6af1df90b8752d5e12627d5734ab54d5e121216491b1682912faaf08110bfc9ad843f360c7b0f628da72caaf4b610fc88336c4e421f38b4abc30042d3a685728abc56543b2a4157ae4e85fe41022301cb72bc35243fc21fd5180e82a1c2d0e1e8704c38345417f2159b05cd87e6c18b61e3b06b382d6c15b61e271670828ec113a1e4906548c472d0af1ec5204b5215ed6c225df0fcd85e6c3d0e759727cb57e5e2f0609252dac53e5e18020d490bc9927f4a602081d0ff68574c3eda0c290f1d8566c1ab608db0ad8826c47e7e73dabacbc300493ce68973a535165e2c6a0a3538cb828842b7a7ffcb8cbc3004dd2e1fd90fd082d02fd2f0c01354b85a72dd2f169d2d4b858d4146a1fd906aa9ea5e15fa15dcad4bd6b642d396a97856a9e2b2952f0c010b4e9559cd65a0ad50b6a996b42c696c97a83687e6c2f3677ecaa4bde59c9a261f9b0aed830ecfc0d68978bb6876d43b223ad13e4d87f52812f6f172f8b5fc5e151a4f16af8bc5fe4c7796f178b8697d9a9e2f17f9040896bf44b0167178f0d827cc1296082b361682dba962f0d650ba2823142f72242d06ac5f45ea076771aae8bc35242c92624d33335d45e165e169d21be85e6415b215dcac8bc5e6cd22f0c7b0f939045ae22f0d4905f4827a418514117861c949f414715e1786a485e6c55fa1f9b0564891eacc2f3b1f0bc95185e1a920adb069d8cabad42f1fa5160e5285e10020c01064c82e64110a0b410678878842d014c178fa2821dae82f0c0104d088242c82f08310f588236c2db6159b062d8359c124e31f6b00bc5a74afce15dd0fac879e4e646081520be55f9e18861799065c51f9e112a320106a48359c11ce2dcd0acd8596c11b6173b28535779e1802164933b49d79e174216d8aaf3c7fcc1a86239ca2f3c5f84477d79e7b95183522b3cf28ff0bdf5a79e2e4a1f38a4f3c56c47b9a74a6a8f3c289c124e159b062d85b6c89cd6ee785c982a4c19264b2d0b519e0b28dcf4ae7054e85fcc6492339ca573c2a742de617f30f7987fcc3bd6161b04758324c15262b4f061e8a22289cf09b10ad8876442f220c01171f83522a1cf1f650ee1831e281cf0b590fd285912becf17f904e296a746a821f27045387e6c2cb62581052d8c13a96cf0d0304e28564aa6cf1fa1051a58d9e3bda6727066a9e6f2bacf0b270aee5b59e3bda0cd50fe65d59e101a629caab3c2ab489596567b5969a00a8acf09c52fb25e59e3cda0c9d05138589c3c4e159b05cd87e6c13361747059382b1c3d0e41fd29015999e3cd20c28a333c2044138a3cbcad33d07f4e2396a678f36822b418aa174d11d48b38284cf0c010b4e85e4c102275a71eef8f67c2ba61f9b05b685e6c18f61f270f8e82d044d1e1dd10bac8236c19b6159b05cd879ec15f60c4731d3824e43cf20815061c96a54679963a78fc896f3414860815043a823d42ef175a78b32830042d3a08111ecf87e6c2f361f2705a089a3c3ba21759046d8336c2b360b9b0f3d82bec3ef61e790bbc824e42d865bcd0fc8857742c2a0c430bcc87ae2b94f0d49064e88fdcd94574a786a48327478d20a2704938566c18b61e3b0b6d9429e136215b10ae88b7c2fe4f179b063d87c9c44fe3541293e830e2ce4f0b2d116051c9e172645273b2182a4c649e1ea30f2988c7c3e360c9b0f79877cc3fe60c8b0af98212c977945278b0d8346c491e1ef30ff987da42de6098b1e2f5049e3fb61e48bf13d489c1a915e278b0d8786c3de609f3058d85a6cd44e1ea3049293932d44f0b9332438794ae44f096d3e7e5489e3d8a597d0ad8826c43fa20bd110f68566c3fb6661b0f248a26c3e523a2cb413c3004f90e169cb813c7ffc1b1a1da305498586c3de60b1b21e385a543d2e1777042787fbc2f3e085f0b2f8357c183217f9256350f1e3ffe788724e3833dc149e1d970b6f8567c2bbe0adf060f8277cd58d49c785c987ffc101a6c870f299cb1c14220be7040b87c5c2d2e1f97062b8795c2eae6ac7860c92b1e10225c86b963d921c10221fe92d23830042d3a16ad3863856543b2a09970fbb8207c3f3e095f0baf8ddbae18f179330a39bd1c13a60d5704079b11ade8f17932ca39ed1cd68e16d3046b9b11af68f0a170bc79b11ad68f0d490bc99751cd88e082506128289484f95d4786008352416221711068b8785c156229e1333d5651e180209410f0785edcf88e1db6b0a3c35242f2615ad0ed68353c127e0b3f0ad7834bc163a26e1333d5691e3ffe08bf055f85d3c18be1daf05979f11e10623e2d333d5b11e2d3a17930b569ee1c2dba0c83054187a0c175e172f1eef9c2ec8f7a1ec50ff2828543f3639e329009292c190e1e8727a65ee1e2d3a179304e19ca1c13ba1e5d06a985ebc115e3ddf0418826c411b60cdb056d85b6c2b360b9b0fcd8316c13361e3b0fbd8221c178e16a7061d87a1c160e16433343c5ab43d8a661b27a6979f4122a67e0b943c30042d3a16ad2e439f21e2e322e2cae43c5ab4f4356c8785c987e4c124a1fad3cbe5921e7fde1f431a8f5e21e3bf217f93583858da910f080104a482e4c3f260925158087a94199208f1063685ca47a5e29e50f608360c2b316b0785068775a960f1fff0f168793c173e16f70bcb85f7c107e0bdf061f8587c103249073cd69641edc0e747b0f1b5241e2f361f9b0bb38c804bff94107aa3d947f2fc0f08950f0a9176adc0f0a0d2b0d8337aec0f173b11fb8596c11ce3200bd03c7ffc917a4c073103878b41a1a17deb103ddc6ca0760d0d0fff9b01e3c1a16dea603c7ffc18fe70fb045f82afc14ae15f70efb85d3c1a3e0c5f0b1f85f7c3c5a49cd3f7e82cbcee36571b36fe8308c13067c7d0b0d8786c1236740115f18790c2dbe1ef304f9877cc3b5e160b0ee5822ac18d60b0b0f7c830441a921fff347d834dc525a764b0ad487b1494d6667b0fcd834ec11f61efb0614877a42e4a16513126879242c921eb9050a879c41932345b04b78c96cdaa2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43db0f4687f54185a1f3d1a475debe18020d4904cd878eca8d97bafa76287f52b75f099b0f1d82c9cb52e4117053d8316c147616490f2491644f35d75af841882c34136165af853d8316c147579af86c69e81ab35f0d49069d8341c2f8e1e272d26830a2835f4caf39575fabe151a09c5278b5babe1a1a46aea757d6af458fa400eab57c5764ca5e09d8a357d375cbffa1f9b0f4387c9c952d72afbcee87b14adfa1df9068697ff4cf5a0caea657c344cd15e08f932c7592be2e2a3201198e96f32b15f1ea30f895a2be1a1a6f2f0f62948bc89066c972097878b4b20d6f2fab9787b1489067ef6ab97dccbc8e5d672fb9fb82e4a8e5f1ec522419b25c865e42413d035ccbe826e7a1aa997db2741471632f963e978da865f42412cba5f4be8fce592eae97c288c42820b830bc19e8d2aa5f6fed0f29594be100260ad054e5e4bebf2e5602ac97d344c82061f9b0f439d65c1a2a5496a097c5a743bda089d05138789c2b361f9b0ba387b1c164e1e870f46903da945f6861283b85762a45f179b22be95bda845f568f0f3985c54112a3201057987dcc19e60d6705b385d9c11ce159b05cd87e6c2cb61fdb0fdd82a1c1776179b0f9385cece79e1ff506089bd5c6d3a7676a5e7c7ca4517d73cf854e82e4cf59e1e2304918294c2ca60c0f04e782d7c2b3a085305df85c4c2c361ef306c59073cfe2e1f36a0e7c5be4525a5a77063093b3eb52e1e49208b830e448825de6bd67c2004129274cf05d8821c43e9216b705bb82fdc596e5decb667c2e642f32792cba67c2a7417264f4f0b8187c0c199e1e5f0adf82f0c2fd61df3048d9e6b4e1aa6769291653d3ea69e0cf90b7c92d3cd69e15d704088da72d69f72fd3f2752d3e18026d4f0b4e54d3e1802169d2d279993caa9e6d4f8aca8765482ae0a36aaa7de53c2bae081128315e53e596e70d53bde9053c196e17d70fa29e81a829f0a8d20835f93e89060a8d130796a5c1872527d05eb5993e171e17ef2d3387f5ab49f6c4f05c785fbc2d3e2cb70f249c354cafa1e713b265b13e9b1e400f3ac79b63cb09e0d0d2c478b2dab09f16e9382782f3ce5f9704f866289b348dce4bd72fdb9735cba5a47273a5b9dedc13121ef3301b9a2dc18460a2306b5827ac1636262f382e8863cd6f96d8f868692dda9b1f0c6138c75d63e8b1e369d32c7c3434f435458f860085a742b2a1d9524c7d8c3c2b3d718fa8319063c1a1a6f56a0c7c30043c921649130796a5c10424328ab47d2d5c19124677257b9c23c861e16b705c78333c2bae16f93247831843d8a0d0d3a47dad5ca91f34ff329b5923e801e0a4f04869623e93464d7306089e3aae11f0c010b4e856543b2a0b770bf78797c146e16f9238792c3ace1f0c6137ab51c3e801e0c610686938dc3fa94b0f8acf9cc3e1822630ea987d9adc1539630f8f869b98a861f0d0d22fb5f43ee41e79f72d5b82004153a40d70f988234415a269433d0787bcc3bd60c2310ff8350c2e360c9b062e827cc3fe666bd0f058212cc01d7a0f840085bcc2c160d8b30075c83e10020d7305f28c874e94a40d7058d85c6c19361ef304f987fcc12161e0b042587cc411a20ad13007de0dc2d01400fad5e96fdc17ca321d058d8326c3de61ff304858212c81f95bf785c9966dc525a73f786c58212c8e3a1ef30ff9877ac1936327ea6fbd56f4d73975f7859096a8aabef094b04158bc4a8bef51f720fb5e7de12161f0b0f7987fcc103668b6a8fbd7ff4f35961f7bdab8b2da83ef1ec53b1b5fbdeaafa6b9caf7bc77e4195d6ef7967082274cbae0d48ab7bc352413362a83101c8566c12d27f54a57bc7fd49bae1f9b0bcd830ec2b760c7b0f4387c9c2cce6f77051b8575c596e70f7065b85714eaed70f7868987b144f3a6b9ca07bd7bcc87b60d7d30605bdde141a5b76a7bbc2ddcf3597777a6169c2142b4a38e2a3bbc2e9413da0a68adbbc7b14e6ee4b7786089bd5ae6ef7d7736bb54dde12120865052250dde2ca25e76bebbc3044baef6b571b4e5b5defcee2cb73abbc79241802169d3f0e877e46a8250430ac98297419fa0839041082162fcef2cb7273b579de2eda172504d4539deacee6b9cbb3bd6a5ccead56778efc9318c3c5d467784e782d7c88ed5a778b0d8786c12361ef304f9877cc2de60d8b0f7582c2c2fd640fd3fdb551de118615a5043c511de3d8a0c11383b8344c826e6b9cb83bd07b4177d50778400822c4bae61f30bfdbc7e0c14455fb786959d46cbe6d4fb7ac1682002ef6f080104a49d6dc13121e890ff882fc42d02097106648362c3de6161b064982a4c3ec63acebadbc262c3fe60d1b0649910dc152559b785c996af4ed6e1ef30485877ac81fa0a23042591c742f063d08bb5bc362c163662d6b35bc5fcc860266bd2af356ade525a0d8b0bc58212c3de61df30ff9877ac2ed60c9b2400532de2ed20c28ba5bc5fac10361df30ff985a2c3e166b36b45bd7dcc184548b786338799c2b360c5b205bc2c9c14f64116af9bc34ac2e561f2b0f79877cc17e616f30b4585c2cd66f1e89219b82622e66f1f9b299bc7c9c2cce706ca19bc200411621f310b608ef529a6f65373a9bc7e6c2f367e36b29bc341c3c4e2ce1044e835242f2678fd1988829cc5a2d41378efc87cbafc6f72fd357e578de525a40fcb71bc2834e46d4e37b21b87a1aec6f4dd70fcd87a1c3e4e52373eb696a5c1aaa1634b91bc2dccfa2d5237860085e6c18f61e870f939bb7416825a9729b3820e2c86f1f9b26eb510de3ec635cebc1bc252419920c9117a0834c4181a09d0b01bc252417260d8b0495833243c5279d7058585c2c3be60bf3048d87cac4fed4bd786458262c545e1ef30ff98346c1526282f1f675375e1a920d3b0f139a672cbaf7cfd040e94fb2f3af080104a4858a412e23bd506985475e10020a9d05c985f0cf5ae2b0105c28794c18fa09590b599435af5af094905c9825943d4a09a5306b83322c5af0b93207e9a17473395cd784008252412160c8b045887cc413121e890b1485b043e421fa91f905435e15421eccb06bdb9643ca5) (ReplayFast.packedGroup 6 0x8230edc898842b72083d0bee8af641add938184a482e4c2c7216ad20b9ad6042b4a1da506648794c2d2217830b98876e41045b5818400825242fcaa981066885b443ea20cc9049a85a0416520ac13b506a60610021731118082a44ebedb18185c98768d3a01918186a487ba43bd20c28e0c0c35243ffed6010b5f82dcc6abe1dfd06b582dac2ed61f6b047587bcc13e61df305f987fcc12161e4b0fe5834ac2c3609cb0bc582b2c3e3617cb0bf98a4b50e021daf2b1982cbc2c721df94040859243c9284817040856942d4a3ac10b77828a412120c29351890f941a75848184008316416420c390b4087eec2e821f410acd85cc4ef5e0cd105148eb03c1032301126983344758180818fed828ec2b360c5b04cd82c9c14f61fff061c94cbc18b216ef04b785a9456022ce9162061c0613f259170fcd834eda6021e490fed828ec2b360c5b04cd902dba6031fff0597bb4042fbe0b930fff825bc3b461e2d4e80cb37ca905ed01bc0ab94043f760a7b0acd8316c13360a3b31a879407d202169cd280c5a74f35e78152d4b96ebc2b361fbb7480d6a544e3e0a38e480c2a74172617e53842834ac3e561ef305f9835ac13d60b1b0ff58308c144668b727ce9187418ba1e530fde962bbac030a9d0fff8344c2b8a575f0f6c8340cacbe76bf500085d9415ca09e514968362c1716178b0f79827cc3be61fcb051582f2c2ed6d0010f38b20043b5e09f92b629e7942c9248b70af892d9c3b26096f0f318328d10020b05062e8ecbc2f7a0b84e400c7ffd00018801854e820f42fba0884e800c7ffc3c927edf2b62680063ffe70ff4000c26e4fdbe47feafffc30042d3a1e810410820e419fa16d8a3ffc30041a92169d0bc991a74deca56c52a8e87e6c2c921e4906bd823ec100e1607393f834e4a5fe726139f292d9c3b261ef1057882f0410420c2135188e7fc186a1e690acd823f48ace0b270aee824cc197a7a4ca97fc30041a9217930f0482c2417420c29061c822a414f60a95062d879943cce1fb325b35c3fe3ffe1daf3b2f827e43f3656c53cf287bec2f0e0b47061385d9c2c921e49245b879c496ce1d9304b78798ca2be0ca3393f915fa9aff0c010b1a828d418426f80a2bfc30043ffe0a7538af834d48b7e1ef1057883084d462621d3496858d4186a16ef04ba82d14d8fe1f65190e9bf946625727f86008361cd7c6165b0410859ec14716c7f86a482a742d3a17930fff85b7c1a6a45bf0ba087bc415e26a3134968e7fc2b52166922a18566cf4be1625049982c9c2ba615dd045987774abee09f30f058342c15d60beb280e87ff4177a08230bc18f1828b7f0c010b4e82d04d7c609a10bd082e84f4be0c35061c87af4ce821fbaa75fc5a44a03976bf8400830041a92169d0bc987ffc8c7e09b93b2f827e43f36624d2b629e794aa3a17670614988742c921e492e8b922dc2b521e090b77879c48a864b670ec9825bce7ca0b450b128798c194609330ba087bc4104215d31cff828e417c6159b0b3d82c9c2cb615dd06c387774e2be55f7053a97b7c2dbe09f30b409003c3c160d0b051593edc2eca1f65280e99cbc2d223ac0a31fc7ffc3b5e3aa1149687ffcdbbe16df201f974bc3fd60bf30f959fb7c3ffe624d2b6295474c43a5d170b779159c12de0b450b528ce7a807f0d490fff85b94643a0b1b0f798312c165e1df9312695b14aa3a0c290f24856a43ce23ac10b48821b42e516ddf8fff87834eade763b05438261c1b0e159b062d8596c164e1e670b3d98b14fdbf1df9059757b7e18020d490bc987ffcb57a6f01218085b7c13061e430f0695c0ceade0b2f0fcd94dbc3df20d3b0b5d87bec148e17c70b2487924c49a5d1706148813c68b6096904a982d04ff3e1ef1061082bb418e9575f844a9d40c1ace0b670bb38239c2b360b9b0fcd8596c3fb61fbb05dd85e6c3e4e173b0b2487924e4060c013b2f97d4492bf24413af35c57e3c1a763aa8afc35242f2617b304b482872bcbf0c0104d085e8413e9765f84fc9fc9aacbf70d53c0a94274c3397a5f8b4e87df411fa17f4a52fc5a742f260c830b418274c4f3e0847247e8291a98bf0c1125359986c3c921ef135f1858d4c08253632d4b5c17e2cae0b57245e5817e116e0c8d2bcf5fe7e18020d490b28829446e260c28abcfc5e4c2c461757050787b3c113e0d5f0f5f8354cf33d639facd09c8b2873f0c010b1a8288414716d9f8b1a828d418720a390fd0828841681799f8f6287ffcbdde1e73044a82bcc2f7e6def0af89efbc3c921e71208f8a26cf43e08db066d82b6c2db6597d0acd82e6c3f360c5b0f1d8221c178e1e8733b48249c8b2215ef0bb7830fc2e8a1da30f168238c1126161b0f0d8246c3de609f30ef98362c105608ab063585eacc63e0af127a682cd4473d631f84a483524153a0c293bd7856a412d21741066482c743c4a17ad0b7682214149a0b35049e82152823f0d4904cd85e6c2b361f9b046d834ec13624bcf0ad85e87e513608db056d8566c3f361e3b063d99da48b2215ef0bb7830fc2e8a1da30f168238c1126161b0f0d87bcc13e616f30615835ac1056355f3cd782d9419ca08af05c29285c72257bef86a487f6c1876159b0fcd82b6c136215b13a0b859a443d96def8b2487f6c1876159b0fcd8266c8c2d79ef8600858d4146a1fc12e4d5c7beeace0beb04f98768c2d36792eaf77d3bbc2ff25200a777d3dbcf9de1e492077879242ff20d49144d8c2fc2db60c29062d825a45b9d7cef861d87e6c2ff23c80a677c78ec1a76159b0fcd87c1c150e1dc705139e1b49e9a0c9d057885bb281df1e3b0acd8236c2ff2289aa7b7c266c4b424a4aabb7c35242cce0967107f87e6c2cb61e270b1d8fefaa6df1fdb051d8566c18b60b2704c39acb4cead756f8b4e8266c14b642e10acd8596c150e08a73596858d4146a0a55047e85772bcdf1fdb051d8566c18b60b2704c39959a8cdf0c0105a0859543faa0a8704c38566c18b61e3b051d998d2b8df16492a37828ec18aa7baeaa37c5a742c921fdb051d8566c18b6099b0ba387b1c130e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b0b95858e5522215ef2073a93835223094905c98238c910e1e5304d29c2143c4a0cc9060491ddc13da4fe50ba897b933c2316490f24857c43ce2a6e10acd87b6c3f76177b06639b40c3b469be104dcb204417361d9b049d91644187e4b0724e68d03cddce292d0b0d8786c12361ef304f9877cc1a961dcb0615829ac16360a4b04a5820ac18d61e6b0f7585a6c2e56e8110af78ecbc16b25939192d7a046153af0e105c9720462ff609c7207397bcc2bde0c3f258388f8c559e49cd1a078586c3c36091b149687bcc13e61df306a5830ac14d60a4b04a5820ac18d61e6b0f7585a6c2e5698e0cdf0c25241a9217af52f08766c2f364f6f05cd87e6c122a09c706bd97bcc1a720c3f25838898cddce38e304f882d242b4a1f2910919a79c1932276ed2f0c300583c2093b05cd82eec138e40d32f7987a0416120c3f2583827c42bde6ee7051485a944245c1e18600825241a924591061f92c1cddce38e30ad482d242b4a0c29109182bc44cb615eed370c266c3c760bfb22c8830fc960e1da324e68d03cddce292d0b0d8786c12361ef304f9877cc1a960ccb0615829ac16360a4b04a5820ac18d61e6b0f7585a6c2e5616394c70a93862f5e38e3066885694513e0925384266386153a0b9304dc9039c2bdef0e184719221ca3ae1e530fc182694147a7085052687894485ddf6185069e67c116def61857995dbc3d25cf618f6caee84166a176f73b085be58ec1e761845b82a34af3dc761edb082dcd9d820d030bdf76d871ac2cec1068987d1506c209b949b0a12859782292cc9b0d9cbc801e503b1496af98306c317af24319118c525ac6c12b19ab586b57ae9612e97635863dfa0d03339796af4801e503b0bdf8a4b43e8abe610bd7b6586ba5e446374b0c77ac17d61feb0f79827cc17e60ccb0f6582aac163615ab0f95858e53981be6184a482e4c1372d2610ad48299419921e250b48b240564c215ef38f782694f83a0a230bc18794c1636171b0f79827cc12161e0b7a106c98616b25356e930c34341a9280610614878ec12760b3b0acd82e6c18b61fdb05ed85fec1a8e09c70fc39986c81ce0d350af79c7bcbde60c3f04448238c3c424ecb2f2f87c4cb5461e430f7687a8c15220c233bea87a94f8398061c7d09986c3c9297a105138566cf35e099b37b663e863fb6159b0f6397bccf35d97a186a487924195216f1058e877b4980dbba18aef9817c2df249a3253187c349ae60b73063fbdb057b421efd36649892c525a67eb380d6f68693361f9b069d8789d0542661b0af89b3241a92fea1061485db4163a176f4cd08d57cc496292d33f5666861ad6176b0fb587bcc3be60bf30f2587f2c2c361f1b0be5877b57f820c3eff50c3524172609090684825a42bde0c3f058e8238c3cda4c070f169a60c1ad60b6b0bb587dac3de609f30ef982fcc3c961fcb0b0d828ac3e3617cb0449ac6042d461ff92a9760a8618021fdb051d8566c18b6099b053d8261c1872439f203e6d2861802169d0aca876543f3e095f24c7612861802169d059ab4c842b2a1d9504cb87e7c12be175f061a82a1c3d0e159b0fcd8359c6402ff218686994db7e430d4905c9858943fca17250f9282ce4409e59af0614957f4116616690bd68253416f21d930f218237c6abe4e2d0bb58208c3be61783384074c8618020d49629082c443e221fc906ab8235c1a2e1e17333d87e6c11f61ea70bb38c805e481d5218acd8316c164e0a7b728071487f2420d0d30a37e48732420baf0bd7ac3033243b5c1449085cbc115eb0c0c490c5a74138681c10fcd834ec11f61efb0f1387a9c2ece93c165e0b7f04122a0cf31900879759d8216431aaf835ac16d6176b0fb587bcc13e61df305f98792c3f96161b0f0587c6c2f960d49053a83435e84215a90614b50841572ddc10f9485aa43c920b1d051d82bd4bd89f42184a493afc1991d42186a4b80843d720b99681082c7419520d6d0f24820ec14760b9b062d8221c130e0b550b1a740863bdaebc1061f780861a9217390f94828e4cb5e1e48dfe0c78b56301dfc18686994dc113ab9410ef68d57c187e0d6b0bb587dac3de61df305f98792c3f96161b0f8d85f2dd7831e2d58c085dbb9783178b0ef985dac6abecec1586064f062d3a1793064182a0c2d061e837ae0b7706142a091505bc82ae416a208910b987d707c3820d48dae0c35242d3a1793048587bcc1ad6355f6760ac30419060a830b4187a0c2e5e1dbf0579a07043f360d3b70e0c34349ab23c7f0614607066fbe0c00ff60c266c14b6159b0b2d87eec114ee500e760c5efc15e6b940fb60c345c2f5e72eb0f5765b06b52a51ecf360c29542bb9a6c1846fac3038d8384c106898d57c90c6563306b582dac2ed608eb0f79827cc3be61ff30695826ac3bd609cb056585aac3e3617f349c06730612920b934860ad604126a15a50ed2833243ca616910bc1829b42d6984c18b56b630493464d72ec60c2cd536821dbf0bdf82b5c11be173f5860c3435a1834483269b64306100216d1046185cc43e621691054896a8c164217216da087bcc1a561deb041185cd42f064da1377e82eac12ca1ff30ae59c3b3b6839a4104a466d061a9217930579b8d05f28215ad0ed6824fc167e613cf1a0c30042d3a15950eca831043eba0c3505438261c1b0e159b062d8596c3b760a3b0f33859eccc364b6729c1830e3f283f6415ca0c300411ae59e706338299c2cce1e6704b38566c17361f9b062d8596c13361e3b05e38341c3c4e0a7b0b1d99f84187222ff330d7d90618020d49712082c443e220d570f0b98395f4831f9b047d87a9de4819a4186c58332c3d960cc90b1c951dbe4830d0d3e7e8b3843e4a5444f120c25242d3a17932ca18320c150616830f4185cbd5082577d7c2085cc42d220a91066496a8c2b521e2106868be0bf0830801049096a8c2e820d0d26516a106153a0d8b05c585e2c3f16084b0f79827cc3be60bf30ff987f2c1a5609ab0ef58272c1796176b0b6587aac1936163953c0894f42fc9a781854e82e4c3b4a16a50f298ecbc2f06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b0fed8211c1a8e0d3b0b248792526e20c2904b4859a43be99371bd6583523c6e30c010f7eaf1c43b7e638306b587dac3de60bf30f6287f2c2f965f697b38828d4e2be099b0ecd85e6c2b360b9b0fcd87f6c3f760a2705dd85bec3f4e0d3b0b2487924949617a10f3882854112a6e8b061c828e42db20c9906428ecbc65d60d6efb38c3004150e16870f438261c1b0ef4710acd82e6c3f360c5b0b2d82854112a099b0edd828ec2cf616490f24830e4ed966ef305d0824242db1bc71857985714a4859c718498ad1c41a2615c50bfc9edf3e8e38a910f436d1c63b7e0b730f629297dc76217f9342d859243c92289b046d82b6c2b361f9b0f1d99da4933609ef0f7e85d141a921ec50bfc9479dc762685b330d87924de16289b0f389e81c107e08db066d92c1c681e6ee70acd82e6c3c361e3b05e39db2c13e60ac90415822ac18d60d6f0ed198c7bc763099b3cc0859243c924f6f044a9047bbb630b1d064a83473db638e917e189586b9b63a5b10ee2879dc171e17ef491882064ac35a5b1860085a75536215950eca87ddc103e081925876a6c7a3620d450fa282a3c18dea590e8d8efac416ae160f04e78327d0462f6912dfe6fac61a921793585882094184a0a2504bb85e3c139208190608929ac3d8a1e497c58a22c42b361edb0bbd8781c108e0a2749588315454820895262f64ac618028cb1044e8225529621fd50b1a85b54b52e08a70b2d8296cb4d58cb1ada182a542c3ae4b14a58c595413e1e4b1860087f5416ea253f0bda7e2c6150e159b059396a5cb686727ed458c566c133672fcc458c266c164e4402d858c3005066208f9067c85be51e6209410f6b85edc3b6e0c190408abcc63f2264af320b63cc61802169d59989040c9a261f9b063d87a1c3e4e4403058c85c643e32170f0aeb82044caae161505ec6ccc6192a0c19375d8575c3f365dfd356d60cc72a6208170b5b826dc1032422f049683044d04e15d73c75b6f449ae59531860083525f46291310ed8831c414e21ff761188306410920c3b0fcd82b6c3b6e0bf925b0644c7046208010b808595dbc6215e7060c9f4bbbc63fc3126899e58c3f361e870fa385b1c2b8e1f27310187a35f7a244f572a8af143f463aa3105f3a88c42bcef69159286a8c714621ff76918628c7a4621db10408b08c3a463f6915268648c6103241033cd6688c6183250fae118fe3443dad8231c8c8bf0c63e2a6e1ade18fe9042d3a1e870f938983cb52e179913e6828d36863091506798c8041ace159b0fdd85dec154e7fbd055c760c61802169d57e8856543b2a08190608858bc3bf21ec5068687f54150e1e870acd87e6c1ace3201329b7bf463e121612d7e8c34351fa1cfd1e528834eb1fa308190608a46443d8a170f3a47877e43ee60cf328317ef462d3a0cd526ed76f46845ef3d10acf99ecc3f361e8725bb7cf4727a20a4f2dfea464327a30c0106a485a742f264103268987e6c18f61f470b638571c174e0867726882c642e321f1905c0821041aba08dd3b03a1b454da20c550f369cc3c19aa098d1b6682d342de20c630614833cc12661633040e9729c8a06162705cd82d6c3ef60c470f2889e7c11721f75060ab85434da31e8d36b392c1b0da3dad105c483624baeddad1c56883154d4ce36cd04e69cc3b15a30d490bc987a34960e1ded066a87c241a125ef306148584c2eda1f7305d982c7589a20a270acd87d6c3c6209f91b6f79346f35a9190d268d840d2321c4d191d093c8c17e9f8d186008352412820d410638829c42b921dc905f387adc3c1e0d810b64bd5442c5a092d040c87b151aa20c490fed820ec18760a3b0acd82e6c3f360c5b0f3d82c9c1ace0b5b0fbd85a9c3c4e0a7b04c38c80418225a9771a887fd4141a31f7067b78d462d3add51067b935cc3e1a96c10bdb77546166a09510edbb94041a72f240c6a8c77e43b6df5518f628206578a208957b28795463e2a9e50d2a8c7ffc2d2a1e9706bb85ddc109e1fef0bcf8217c2cbe0d5f040cb79442c5a42fd5c28785461a92171d05138566c3c760abb265b7794685fabc50cf28d70f5b7220801054e828652f21f65186008352418e20a710f5b85ddc2d5a0c490fed830ec2b361f9b06b38789ddf21ca518fcd96f3314a35a9769488983b64a308170b4b9c17c3fea0a0d0acb99ecc82065d12de28f31441432081704db8213db721cc51d22882f9c2d2e705f0ffa85ab4b7fa7a1ad228fa1442d2a17770b56ae1463d8a0c11258ebae43d0a31ec50600835251f220c71053887adc2d5a0c490fed830ec2b361f9b06b38789c6402ef9186868c7dcdc6e0cf6c7c8ede45b721f7918ffa9881b6f230801054ea5e462c321e19048c834643f1e1601042ea6e43b72316ad211766e463d8a21f6f5c8c30442d5a6b9ce5c8c7e6dfe418b918600994dca45e1f9b061d85eec18f61f272c8b9986c3c920c3929979257bdb2308010500824041ac22660fac8c8f441215b5918fb297f9464399591860095af41a91a591840c830442e2eb190fcc8c765ccf661f9b0f4387c9cb52e0a350b1a82b55cd81b191843bb464689067636c8c8d32bc845de1918fcd9baec9badc191859387c9c114e159b0fcd8596c11b60d3b052d8a16b1d2361037b48c3254fbfa6ebaeb48c7f6daa420a3af348c3064fe2da691a0d7908bb8d2308014d4882523f52309f905d76ea462fb22161375d66a4619921e910fd485b04bfd98a918fcdbca461a920d3b514874a46d99e169cc948ef2446abe8290d148c789cdd763cc0c148d6af45c6259b6de48c35ac2ed608eb0f79877cc3fe6090b0bc585fcd5121d4918fb285b942bca321d161e87c6c19361df30ff9857cc1096a8919718903f391230c890457b3d843feaef610bdf82dcdbec215df302f85be43db2176f0fa2bcc443dfa698306b585dac3ed61ef30ef982fcc3c961fcb0b0d87c6c2f96bfc1061f97bcc19aa1ec74588c85741469f311cf0887f6c2b360bfb0f6397bcc187e1e2d1a078768cddce292d0b0d8786c12361ef304f9877cc2c960ccb058d8292c1296) (ReplayFast.packedGroup 6 0x1f9b39138b383ee537dfd0bb36dca6164e1f270acd87e6c144e0d3b377b61ca67dba72fcfd94c5cecaa3a165b04739d40bd6531fdb051d8566c18b6099b0593829ecb52e532ef194c56c41362dd290f2485924823e289aee94c7f6c1476159b062d8266c164e09872d4b9e7bbaa530cd10f798332cfcf9a5298ae2963f38a53d9294c9485a54109e71fcec94c2865b0519929c094833e42df2912958948575cadf9b129b78b82a348ccd91298bf785abc146e17e17164604a61802169d4214b88a42b2a1d950b4b82ddc3cbe1781731487fd4e7866536f314e28a554520d0d329b9b95c3f360a370f4399c3c801daa298acf87c34c3458a298f7e83434ca6e1f9b0f4385f53c453c4290686994dc3f360c7b6e146f0a6141a9148ee14c30446d399c298fb285b94643a2c3d0b8d8226c13e60bf304e585b2c2c72a980e214f2e448d39842985c785fbc9685b8298608a60a3b0531f8f2b7e660a77192c8290fc7ac3039053b6c952e4ac3042d2a169705bb85fbc3cbe0b5f0b57ad28411bec1c9067c8283416e6914922319218c525a56336ba4b9f26129209fd0efe8d57c1ad60b6b0bb5823ac3de609f30ef987fcc1a5609ab054d82d2c13960acb0b5587c6c2fe616394e608359411ca4b170589aa60459d215c30668828cc14da0cc8d2e4e9b041002094905b9b4724110216110f0885a5c2cae0b574d64b87242bcdd1c9ef64b07256181e1c985469215b4393e6911618707261802169d0aca876558d91dec9d86085a5416ee17ef0f2f82d7df592b4a0db64c26e5cd9217ef5e6479b2761820b5f716471b26146e5c9d180e7eb262df20a0d0b74a4a43359316f9796487fd4141a83090acb7cb26e0be5b417ac88d57b25930b35418478b2739920ccf0f2f87afd1c92bcc9b5ce87bf59c919cc98b4e85e4dec92f8c90f6e82774164617230f918228c2eae0a0f0f67a7123f193d8c95c64c3434a91dd8c9860085a74bdfa16950aca876542d2e0b770fc785e0412ba1f5d051b85be4c61eb4a10506a5d25ee920d03061ab2e443d0df749846f82dcdae9368816c1865d263dfa0c35054385a1c3d0e098706c38566c17361f9b062d8596c3c760afb0bd3826ec1a0e0a3b0f33859ec3c921649061c828e42be20c5905ac823bdf29208df05b98d57c2e8a176b0ef985e2c525a84a0fca4d2d9c3cc6166f042c82d156b22bf21054a8599414caf10933f66452707123b9d06b585dac11d61ef30ef987fcc1216178b0bf998cbb9c93cb912c8b639261a1a58fcfb24c24c54c920a190fc787b3ca3f9a649d924be9242e1a6826fd24f6925694251fced24c2cd594920c0128ab85a7394934df70f7e85c351721b2498b4e85e4c3dba09dd059185c8c3e4608a30bab8283d38930d5f0bae8354d9121cc4986a4830a43c76093b0acd82e6c3fb60bdb04449986b0893084b339787fcc1936321ccc24c20c55091e849c024827435093170d04d8721262f324d8d045c7c12610024fb7253e85a0320931fa529de82a542e4a59ecc024c7c841511ff89e4048277b7f131f0d4e8477e26165e0b0d2ebe7be26fa1e530f171873e263ffe16df5d84b36242d7dd789854387a1c2b361f9b0f1d82b6d6711fb898600826c42b62b38905e8878ec1682159b05e09049b67130c0106a4826c42b621fd105e889bb307130a0d27577f6262d3a6b2d3a8195cb485c1ed898b2d8229cb52dcd898f62a6625ab121f1558c4756274b120cd53c0a971bb4b130cd53c0a85c248cde5a9745888266b33131fff0befb8225ae12f188c4c4c78b4eeedf189f0c4ac626d5fa1f9b069da4603c313a4890fff929ac2c921e490f6cb22241a6ed4890acd87eec150ea68904538596c14b69a8904b769a262d3a5a970b1a828d418720a553d4b66a2618021fff0f168768c681e6ee70b0d8786c12361ef304f9877cc2c960b1b05258252c1056172b548885bbc16120909351882d03a9130b27445896a5ce4fda4898bb282b9551121fff4c44b22241a6d9889b842878b49859a8898fff825bb91134a6b357e859243c921f9b208fa5c23c1131fff1aaf835ac2ed61f6b0f79877cc17e61e4b0fe58586c3e3617cb5fe0825bbae131fff3f6f65c2615b60d3b0600835241362779b3efa6ec27e612750304e29d5bc3ffe0d033f6fa4823e6130d670bb38566c3f360a870bcd87c9ccacd8309ee84a30257a131fef4e84774261b1e8c08ce84e30241a921793041482094184a09c9040cb18241a260af30ae29d5bcae065e6f0fcd859243c921e27064e879b56211f1098ee68244b62130c015a049150cec760a870b438261c1b0e159b05cd8316c2cb61dbb04ed8799c2cf64b6704f897ffc10420c45041c718263d3e0b7366d887bf43d8a4a6b0f2496d0ce4fe88b10b1a8566c18aa39fec904e9024150e098706c38566c18b6165b05938799c2cf662c4d604d6d0c8acdcc098f7ea9a431813d4090f8a9946b68130d030f4f75027c8125fa32b0d79026112a651ad204c300511621635051a8566c2caa1fbb05a087e841871c8098b4e85e4c3ffe0b03064182a0c2d061e830f698274c3cae17f7046782c7c2cbe09bf0b2e82d7416a608d3045f9ab6c1032a7f1ce3885cddc6e21ec5252fa2fc597e20af33cf3a8fc397e35f690edf62fc7aee2a3f10edfba7c416e67cc3567868fc618020af32bb7bca449ab21f9b061d82e9c10ce16490f249bc2ced9671db05cd878ec1a8e159b27658211c1682165505e087ed3d3e30c010edf82dcd59e21fdb041d830ec1476159b05cd87e6c18b61e3b057d8251c117609bb0623829ed95e20b41060083525e52216d5044a87bd42bea081d0ad09db2c18520bd921bb8216395e30d490b2a87f543f6a0c510614856a5e5220cd5050a82254f35e4b0713ff8e38c1addacf18600859243c926f0b0f38820fcf35e4b0737738d03c3c3609f30415822ac18d6d0f105a093b2c3c120d4705cd9db2ba1e30c010b2a82f0415e20d6f0fda8768c108e0c470b238566c17360c5b0f1d8589c3f8e631eebb8c352413361d9b0bcd8566c1736)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x639505468779d98b1c0d98fffafd641a1a0cbedfacc7ffd5eb20d0d05a77bd663d8ab358d7acc20041292a65965ac822042c221e110b2b8335ce0bef2c90bfe8d57c1ad61ef304058242ddb21cb598fffad5641a1a085ed9ace60a464020d6705b385d9c11ce159b05cd87e6c2cb61fdb0fdd82eec2f361f270b9d93b3b6ab31fff72ac834343e7de5598fffa15641a1a15f6c2acc7ffd1f320d1f0b5f82dccd80ea9598fffaf0a5f5921ec56b849c0243ffe0b2f772cb056723020d3b059d87e6c18b61f2745287b9663ffee6592dfba1124b57a292d5280b65843b5de6598f7eb06034cb31fff7d2c719663ffeba597d2cc343414adba5986a485e4c3ffeac590ee282094184a0a250f8b859dc1b1e1fef068f85c7c193e09c90ba9ae664151a16f9041b6b1661a1ae458e62cc275c186e15e70b6b87cdc166e8f98f22cc7ffc3e7e0cbf062b857dc169e091f042f82714161a0d370b7cb58043e2afb2948c0641663ffebb090b6f681661336179b052d8566c3f36165b05438319c2ece08a77ec463e6727320c110686ab064144e1e270acd87e6c13360b270f43b6e66b52e83e90b1a83454a46e0d553eb67ce663c921fdb750cb5a4327330d490bc9adc64104a0c250512827242ea6b9990ffabd664183e0c114e847d666166a0a0d041b830643fc2f998d2ccc771c144e16ed064e7e6663d8abc98dcccc7b659e321e9f05b9b6a64155e09f90608820643d8aba99059a83434d5fa1f9b0bad82b6c11f61ea77b4ca3a6530920836c74cc24c5a831f6998b4e8270cff7a16430b3d82cf4157a165b06c3858d37533bf89060f76a6690c6446306448304410321ec5494c8307c3e1abd08c94cc2cd5b932bc99041b8a4b5cf92577cde4cea2641801dc99ad5e974bc3bd60beb0ff587bcc13e60bf3066587b2c15560b1b0ad587cac18020c110f62b7c64106ea899854685fe4d5fa1f9b0bad82b6c11f615b104d8b74a43c920bc15a8c83543be33292d2bbe858e4f1029cc0e78cc2bcc1822081956046dc661a1a08194b8cc7b15bc32ce18d38cc35243ffe081f0fcf8317c10320c110f6283434deae0a870f438261c2b361f9b062d878ec1ace1e271670828ec6402089d330d9b6b43c91cd19851b8306482adf5198579b56a36a33169d1f9f8266c14b6159b0b2d87eec150e08a7642496a5c2bba0c39057e828d312330d490bc9856b43b5a0937060c82a3508329a19058e7f8663e1aedb0df0cc2c55dc31de199900bdca48905ee198f8a9d4dd6831ce19a6eb87e6cbffa1e870f939cbf4ecede619990083434bff9c619869d87e6c2f361f272d4b9a45b34330a27750cd1d04b52daa1985b9a77a3943308f90b7c87795f832a6910f7eb6fa417ae1dd73257a4fa3f8330b15060c8e3054392cfd10eeb6b0661a9217930ad6876b5bb61b419864a9baeba8330c2f4a0cc2ae411720b9904a87106618325c7cc20cc2044151a17f96ed88289c3c4e159b0fcd8266d07d1f0198bdf8237c3b7e08197ff485be43bcadbe9065b7ffa73bd2d7e906a2830441a1ad190d7f4d7ff49bae1f9b0f4387c9cecedd7e9fdf49cbf414b6165b045396a5de7d1fbe9d34887bf5e7d1dbe9854685fe41022e6915ef4835159811f3e986089e774bdee93e986869375c3f36179b41f4c30053dd2169cdef4c300503d2169ccef4c79cc3eca16e50af282f94643a2c3d058d85c6c3e360c9b0f79827cc3be61ff305058322c2e961fcb0f058272c145615f30bb58212d6dd21dbf0bdfb3ba303d3081112c087e6c2f369ee9863d87a1c3e4e4596e774c20643d8a5ef75c146dba62d3a179343348337415ba0c83054185a0c3d06165d05ae82d4c11a6bb691dceafda43feaa76906308b1f4103217370ae2b8ec4aede23bf0afc82ebd19d2a7f104ef633a6166a4d5931b3b43a551d21f9b061d87a1c174e08673c36879242c924cef38ed6a3a61a920adb069d82ac45f7e0c28e874c200418020b5105e89439c16820b21338e6fda7f6d21737060c82a358ed20c6120fe8e1742f360baf0fcd857e4cf79a769ab57835bb8ed315c524ed88efbf6d32c7d25176eda6138ade6941b4bb5a43dfa946928d182cd481fa08190608af9a4175e09f94cb460da63fea0a0d04efbca44fbfac808f6b4f95a4103251a3068183044801ea5695f34bea43cad32e316134695a6a3460c11059a9003d7cd20baf4cb4c3434aede82a125b38764ccc361e490f318328c9ede4cef4054827bde0920d6edf34fe1053851de698b9b830642ff217e12df4739a618020d0305468204479021f9b0bcd831ec3d0e6d9ec334c5a742f26f4690f6e82c8c2e4608190ae29679c18ce159b04cd8b2dc1a1aef60d134c27159f51c269840082525df12d491045887cc58d22a2a905a4858a5d091f46984e2ba1a41032c528ca34c20041292d4911718822c43e62c6910b148bd04a205e8698efc834342c5ed5a8c434c30042d3a1fff058c85c64142e09b70bc78353c2e9e0acf0ae785ab41a1a1ec547d473ea61832bf28c7d4f9ea4112a0cf30fb983044a0c5e7a9eed482f3c16e683a9040cae0a42ff215d769d4acea4141a400f06309d23b6753a5b1052774ea63dfa4dd70fcd831ec18220838c1d4c23e42df2cda95c14776a71b5208f90b7cb14a59b530c190aeb636a61a066b575d48a04a3ab530d496f5487b24103299a8e2d4c566c18b60b27053d8261d4d1199a9943e8a6f41a06aaa90bc99868c18220b350f249fab42c6a1f9b06a685f1c85b22ce0ef54c2064c3ee576f4754adca46a818ea9979ea9aa43f361e270bb38cd7459c1a6a9861d856ec3e4e7576fd54c5fe43bcdbaa986008352418e20a712bde6aaa7795209c506818764c12ce165b0b1d83045be51a2a984008252441821f5137216f2a618020d496854826043d9209c5068194cdc3b261f9b05338799c12ce0b9b062d8596c13b609870b1d8206418221e491670858d43c9a09f0e854e82a4162a7337375d682a6dd5e09c54394602a61802717106a46fca62ff2c528ef94c30041a920c710538829239e53) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0106a487ffc1a820bc90efb8343dd10b0aad61026a2174e328f98e442c355d810988858fff827dc3f3e163f049f82cfd410bf3050b9f7021618021fff0b208790414ae9f058b56b0813de0b09970fbb8257d1e0b175f7b82c5ab54e31b705850785ab52e0bf4f9040c93ddc2f361f9b0bb3b9863760b0d496f02acc141792080f0b56b9813160b08117a7c7cc16155a8f98d982ec415860a093f059fa8c162d5a8f98e182c5ab5060b169d0bc9b0015d20a0cdd064182a0c2d061e8305ae82d4c11a608195c8283435a7f2e4050f62b7fe3720b0c610ff09003c2e6de905db8cbd3e418c21fe12007822db620b0d490fe48355c11ae16ad5fbc831843fc2400f0ef37781616e68e05068782b5c2d5aaa04c702c3525f40a0bc9040782ab5cc0bf4f906309003c10221ed6fd02c3524155aaa050fe48355d8409aa05e002b801554318a058fff857dc2e9e0c5f5e02a08142d7da20584d6b08161822f4f8c102c7ffc135aac04de02c2dcca0761fff5a02ab017e00a0c610ff09003c1a6db4058fff858b4e012771af202c5a742f26f4f9066e8320c150616830f4182d7416a608d369fc85cdbe00b1fff045f82afc2c7ebf78f002c24fc167e8f98e002c7ffc1a3e1f1f054faff63bff3e3b10bfc9edf41a26ebf9230b9f89c3f360c3b0fa38571c10ce16490f46a33e41ade5ef30fa29e6bbd7f31efd06008abbdaf126d9ef9fcc2b6c1a76285ae9fcc24c578520a0d063f87b141912acf97afc8a4b42f1684490ef985dac6abeb5f8fafcf97e56bf31dbf0579b4be42e5de5f9868985cbcbed2d2f9050a8245595f20baf78fc87e6d03821efd4f7c7c7e61a92175b047d87bec11720ab94a0c825e43e521dd94150879233df30c3b0fa38571c10ceccf90f24859242c26c6f90f4697bcc8cf5c6f9b07e98e7c6efe16f1049db3124173616fb1a2d72be690c644632b19b9f255ac1d2f99e3f93565eb822a830f1d834ec2b361f9b0fed82a1cf0daa598d67cc77e42e5dccf985ac8a60319f3efd105097d3e62d3a17930fffafde42c460b230b9187c8c114616d30bab8235c141e1e0f0f678227c1abe1ebf0bae8354c157e08190f62b22443bf208aedfbcc7ffd59b2f7790ee28225c3ceeeb79048f7dde63ffec7790fab8583c193eeb79065f71de63ffecb7904ab87fdc2e3e1f3f75bcd920dc322ffd8e5bcc7ffdacf21e7305b987795faf21f17064b825dd7fb20d1efebcf05e592f2e97956bcb15e43b9dad79dcbcb55e54af21f5f04e2a45e3aaf30a11066b82714adf9a579c2bcb15e6138ad5a8c2bcc2b5c121ef018dcbcc2c55ea320ad7770c7a5e61a1e08194b9c725e63e2a0d15416cb56a415aea178c8bcc5dddab521f5ed0bcf56a59dd1c1798fff8295c3bee16bf068182715ffb2a0590fcd834ecfdbe56c54e5c759e63ffe97d948dc833e42df21ee5513c8295c3bee0d1f069b82cbc3b5effd90fcd82b6c1a7671172f0b9f01344f30c0106a4a2ee5df720b110b8887c442f9209810fc08345c3c2e1de70b58992bc183208db066d82b6c2db6159b05cd87e6c18b61dbb057d82c9c1ace0887063d87a1cb79a0927350b96a5c146a1635040abbae41139efb9c3dcbdee418321ed77e0c7dee618020d4963dc831c42f6eb4d90edb71ee63d8ad0c0c3dcc35242f26082506128289412ee0837620c82abb17730b3571dc8325c12ee0d8f5e8478ee73b720c190af3830dc13ae1de70f6bb28633b73f5b9496485edc3b6eaf310f6b7d6e618020d49058885c443e220d170f0b8779c96c208db066d82b6c2b360b9b0fcd82bec164e1f7b063d9805b23730c0106a487ffdf5720b110f8885f2414ae1ec5735c7bae62d3a6617057a82b5416aa70bb0b6c856f43fb1e6b9840cb7ce43c2eb4315e187eae63ffeefd95c5c857dc3bee0b4f068f8217dffb21f9b056d834ec2ece1ec5465c9d40c1a0656c53cf2a72e723021e490b249c9fc9afd8cb98fff85afd2972700966c4652e63ffe16df48c0b8ca41a6e0a0d54ac6e2e618020d49701c876c418e20a710ee487adc2eee0d810b64b3ce419ee1ec56f9487f6d8b520a3aef9cd5ecc18f61e870f93a9a239e730b35040ca0ce41a1e0af34b9cc27142d3a570314de87e6c3c4e17671670822741a062bed051a858d45e7a0c67061c828e42b360afd0ade9759b06730d13669c85c5464020d670acd87f6dbe51cd39f89c87b1410921fdb041d830ec1476159b05cd87e6c18b61e7b059382d6c3ef616a7053d96a5dbaa1f13984989305dcc72d839040687b152b22342d1b81830ec3bda17ad0fcd85bdc960e0adb3773a61242f6e5e27043b798e63dfa355f06b585dac3ed61ef30ef982fcc3c961fcb0b0d87c6c2f961ec50b4ebd0e538721f9b064387a1c4c1e16350ade82d5338731e27044e877b42deebfc1043b7d0e79e52169d063d87a1c3e4e5a97051a858d418721e553d4b760e610921fdb061d89d042b361f9b06b38789ccc2e1ded3d03780e77fb2be19686085c555fd1ffd98bcdb77637fb3167706c787fbd1f31efd98fff82f9c3e2e0c575f0c9920c3d8a56fccbecc23e43e2a0895060a878541a2adbd8ddeccd03c5259dbd98fff85fe43bf281d90b0bb8f643b6217e70b3babfa42bede3d98fffbb764182e1eb706c7abfa4169dddd98f4387c9db731edd98517876dc1a92169d0fffb07654bb217c97cc88295b4bb31fff47ccb67641a3e700954ec767663ffe8f99068fb3e2353b31fff58eca3e6520b216bed8ecc35243ffe0a570f64a66a415adc1d98506a7b6303b31fff0f6bbeaa598b20d36cf6ce6b641a261db70f0b87ffd2db2971954ac834db2db30d490bc987ffc144a0c97068f827242ea6b998cd6cc7ffd05b2f2d9068fb3c643d3df2d98fffa8b6414ae0d376b0085afb45b397196ad482b5b05b30d490fff877243bee9591143e8343b59b31fff0ffab53641a1a1df6da6cc7b15e731d4d98fffb196551b208f90b7cb6364c729f8d9852dbb625fd81d8d985468779c106ef0d8d46cc7ffd61b20d0d048f7c3661032ef58d86cc7ffd81b2) (ReplayFast.packedGroup 6 0x1f9b046d8336c2db6597d061d8321c3d0e159b05cd8316c3c761f7b05e382c1ccd0da8e58fffa039410ae09f706a787e7c2c7e0b3f72b285be5123180e5efb2bfd96109e09cf4ab277d961802af6506a0b08135ecb1fff7bb28317d2549f765f5b2bed942d3aa7650f6eb08134ecbb9650b7c828dd8409fb6584ab87d5c3bce16f96f127ad961802093179b2879057c49f365860085a75160a15950eca8207c2ebecd18c1b2c7ffc14220be7040b85a5c3f2e0c570f2b85d5d72ca16f945828579b2acb0ccf4434795963ffe085704fb858fc167eb965c4b28253c2f3e1f9f0f1f834fd8c498965d8b287e3d3e09b165c8b282d7d3e099165d0b285a5d3e09a165ff3285c7c3cbeac44ff32f789416ee9f04ef32c7ffd60caf0654b32876c417ce1eb70efb8203dbc4996658fffa69941b1e1f8f04a782d3c119e1ecf5622669962d3a1fff71328337415ba1e570bfb822fdb68a1736f132c7ffda8ca0abf062b857dc18be92a504d687ffc2d7e886506a28231568cb0c1143e2751971d4ac4650b3b82ddd6e09c4658b56b78943e2e16970bab9c17c2bce0a0d7f0c8565b10cb0b7357927c19612629064d832c35243f92c884c832c30043ffea5a50f3982dcdaf4a0d410efb8203c3c1e0d0f060c82ab42ff209c55d5475e963ffe9ba5045f8315c2bee0b4f068f8317c2c7eb484cdd2c3065e74a1f8f04a78233df689f3a5fed287c5c2d2e1f970f2b85d5c19ae0aad3f577f6962d3aada5056e85fddf40a1dbed6d2e56956b4a88850556b16136b4baa050bafaa2132b4b0b770f7baf8934b4b1fff4cd282ddc3dee15f70bfbaf893334b0c0106a487ffd234a0d4105e4877dc101ebe24c8d2c5a742f261fff575282b743da608bf0546ab294bed2ee84d752fda94129e8ea58fcfb1893ed4b1fff7152ab2941a8a86a50fc7af894169d86a5ed52b78942d2ebe24ed52c7ffc157e0c5f795282314102287c4f952c7ffc2d7e09ad4952c3045e009e2a58fff87fd4e0be9ca5054682235140a16dece52c7ffc151a0b4ed652c7ffd294a84a50fc782d3c119ebe24ca52c7ffc2d2e0c570f2baf893094be8a505bb8207c12beaf2553927a2963ffeb0a57222abc942d5a15f6d852e42942fee8b04c852c5e4c3ffeaf2567928274c117e1dbf060c85fe4138a45e6d792c344d0649cf25e992b5c941432081758a275c974e4a0d8f0ff7b91134e4b1fff5192b6c942d2a1f8f722276c97564a1ecf06afb9113564bb3250faf82bcc3d5aa268d992fed15c889d3258400832041502e444d192c2d3c10bee444c192c7ffd1a4a16950bcf8217c2cbebe255da2830db1a4b169d0bc987ffd024a1ed94892833743da609d30407822fc182216ad040c87b141a1a8b45431282cd42ff2e404c892c7ffdbc4a1df70b1fa7893024b1fff77828317b7c4b16ad458277896182290c4cf12c7ffc3db20c117a7cbdf15218a162d068f87b143e5a9dc50bef71896167eebc4c312c7ffdc44aaa250581878fde68a1f3ed512c7ffdf84a0a9706bb82fbc10be165f4862788963ffe0d3f04dfbcd14197dfc258b4e85e4c3ffef7c543e28320c150616830f4187b4c13a61e570bfb82c7c16ba0b530469822fc103216ad45a2aa8641a1a0b357202b4fe4477ee3b10689835bc3e8aebf967e2820fc3bda0cd57dc48a7a43de9cfc5c182878b4e04df7c58bc987ffc19a6175705078227d218a0abec3e2c7ffdd78af4f90b568347d1789ebc58fcb87bdc3c3ed244c5e2c7ffde9f2162d0b56826b43e5a0c570afb8247c2d7e17df05b9a77163ffe0b2f0efcac31582b21fff4262824c412de1f450ed1bfd1456be355f0b0d8786c1236b2456522a9314681e1ef304f9877ccccf6f8d90b258772c16360a4b04a5820ac2e561f9b5488834ec197616bb06838309c2ece16ef1d97baca416b21fa5696282f643f76159b04fd82fec180a9049048aa0b13a58b0c01064c82e642e0a224105a060b161a92179304fd82fec180a1645052294ddc3b66515f4054830a42ba67f9f3e42693163ffeb3450ed7613163ffe0d3725b085b7c12de1f457fa28d57def22702745026c31611b6ea19131f643162d5aa7454ba2bd3e42f3e8744ffa2c35ac2ed61f6b0f79877cc17e61e4b0fe58586c3e3617cb5fe065d161a921fc979a269d16132e1f77478261d16167ed244fda2fa2143b9dbb458689a9543b68bab450b56830451689ab45859a8283576098b45a0ccbfe23e68b16ad7a7c6cd162d3a17930fffb75143dba09dd066982b4d3e0a0abeeea2c5a742f261fff64a282b742dba1ed304e98355c101e08cf0b2f822fc103216ad5502830441a1aff89059ab9013928ba2456a22b4515628b084f4434745163ffebe450b4a85ddc3fde179f56228217b7c8b1fff772287ddd6889ee458fff83045a48abf790b1685ab4135a1f2d0b5f85f7c16e6096f0fa2930b5131209251c71b54a42c35ca458fff85b7c141a8a04d922c279577b1d2458fff827dd460a163ed122c7ffc14320c170f5b8363c3f1e094f05a7ab1161a1a16ad040c96ff5e9f1b445fb828317ba88b0d490fe4b0213c88b1fff482282f9c102e1f170b4b87e5c18ae1e570bab8335ce0be0af3055687fd54a5190458fffa3e143b6216b70b3b82ddc3dee15f70bfb8283c121e0aad4b8263e162d3a17930fffa21a5270a1edd059185c8c19a60ad30f0782afc2f7e0d0304e282bcc155a16937a7caa2c418cd9385860087ffd0d0a888566c2835043bee080f068787b5c155a8b04e6c2c7ffdab0a0c5f04afb7213ab0b1fff7742a16142d7ec5858f4fb92130b0b1fff068182715840a0aad068f834dc102217f948c29c45c3ffedf88c8c2c7ffc3c760d3b0acd87e6c3f761f2713079d45c1871ee858bc987ffc13a608bf0edf85cdc15e60aad04e2830642ff2ce68c342c5a742f261fff614282b743da609d30407822fc3b7e0af30556a0da4a3460b35418270a163ffea48576428317db90b08df0556a9c63d90b8c85510287a7d69098c858fffa82142c7db4858fffa88142d7ee4858b56bc063490b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ed90f629fb7c3ffeb465067c85be53fca1daf0597834dc1022b0c53ad767f963ffe0cf90b7c876bc1a6e0811630c9c45bafcbb0c57c6c8c83bcfcb5a970b0a82b141802169d61f29785c1732179979fc9099c168215dd0fcd85754190e1e8705aa820d387cb0c010b4e9785de7f2320f0fcd8336c18f60b9b0fec87dec3eb217590aee82d04df7a5e7d053c8210c795db9e58fff85ab4117d99e58b4e85e4c3ffe836554728337415ba16dd05818320c15061e830f698274c1aae080f0b2f826fc117e0819657285be5bccac6e50f628304559f2fc24e372ef0a42ffa419904efa2d15c90a79ad05799e79b95cb1737054687f85ff120b350f6c87b142ff2e3b17e12833e4175e172f23de8c83c7bbe) (ReplayFast.packedGroup 2 0x17ef0f0f8247c163e9f04eb0ae67942c5ac615040bbfd938c2b1fff5d0a85ab414adba158fffba8542d5a1df6f50ac7ffd642a16ad0b1f62856151a08116bf26c8563ffee2150b568317bc42b0a9d05c987ffd73ca84150b118788c12460d230ace832fd72ca0af90ef2833943dca671705568224c177d84158fff85ab43e7e0abf068f8217c3ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f490bf385adc2cee0b770f7b857dc2fee0a0f5cb2823e419f216f905db856dc2dae0c19458282a34115a0d2d0408a2854873a0aad3257b0645cfc99e158fffb5854171e) (ReplayFast.packedGroup 0 0x3ffeed15050c87e3c129e0b4f0467a7c13da2b09490fffa78543b62))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103)) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 72, 85, 90, 113, 153, 169, 180, 193, 201, 207] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h72, h85, h90, h113, h153, h169, h180, h193, h201, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b36 b42 b45 b56 b76 b84 b90 b96 b100 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x738163a031c1d1d86470247402383c3b8187068741438383b020e040e800707ff783fb01fb437d817db02f607fe81ff06ff705fe01fe877f037f605fc19fd0d760c76f827f007f41cd83dfb077e0236801b07eb7037e03d686eb02eb603ac1afd057e06d6f02d60cd680bf006b61eac1cfd03560556e02ac0cfd0656027ec0958115a1f2c18fdf83cb023f43658065b0e96007e834b014b704960fbe818b068b60a2c022d06160fe6f05e60ee68173027360f7c077d03660e66e0ccc08cd006605a6c06980a9a194c1e4df032601268713031361b7c0b7d01be02c6e0e8c028d0e460646c1118011a0f0c070de1d7c1b0d05860e86c1af81a1a050c190dc02181c1a1a0c0a0d8303015f432fbf04be017a863d023d603740d7502ba0cbae097401750f3a073ac0ce834ea0a740275e1c740c75023a043ac00e83f6a0fb407b5c376802fa1db41e7d866d026d403683d6be0eb406b50d5a055ac0568116a00b41f35c0e68366a03340d35864d078d41468186bc08681cfa1bd40bd58775037540ba833ab8275019f403a83dab076a0d3e829f7c35a815aa02d41cd583350135411a801ab87d501d5436a816ab01aa0eaa8355015578255005543ca81cab032a0d2a829500957022a013e821507e560f9407950dca05caf80e5076541b280b2b0cca04ca806507a57074a034a86a500a561c940c95024a044af004a0d8a80c5074560d1405150c8a048ae01141e15070a030ac3428142a0215fc3828082a0814001587f9071f41fc80fcb86f902f943bc80bcb0cf204f287b903b97831f011f415c805cb0e72067281390639704720072821f07d960f6407650db2003ef82d900d943ac83f7b02b20cb28259005970f3207328199029961c64046507de03def00320fd283e901e961ba40ba501d20ed2e0da405a504d200d2c3d481d4a06a41bbdf86a902a940548394b05de01de8329012970452005287c903c9607241b2505920e92f02920ede836f024961e240e25031202dee1a240a250cde04dec1848037a1ebc0425f0412001287f103f1607c40ebd0de205e2e03c41dc506e202e2c3388138a01c41ec5e0ec406c50d620562c3988198a00c40f45c0e88368a0b440345875103514328bf04a200a287910391606441a450122035ee1c440c45022202c2c3308357a09840e85e06841a8505420142c3908090a00841f05c15781e0a0b0403058741034140a08320be01041e05015e0702c0c08340a0a040205c3808180a0404000587fe03fe40ff037f3c17f007f21df80df9817e072f4197803f3812f07be41df00df30d7c057c80be7c39f019f204f808f9803e07de411781ef381de06de416f006f30ebc06bc815e065e7802f07cf402f03cf3073c079e81cf069e7053c013c871e031e604780879003c0fdcf86cf03ee40f70377305dc059e80ee076e706dc02dc866e026e601b81eb9075c0d5cf055c019e812e07ce607381b39059c019ce1d380d39029c009cc3c703a7a0d3dfe0e3806390d1c051cc04700a7a1c380c39c107000721fd80fd9864f06f6407b03bb3c1bb00bb219d81ed983b601b6435b0127b82b600b6439b019b3026c046c87d603d67c0eb016b20a580259804f011641f300f3386e602e6407303b3306cc02cc866607a67878f06a64153005330e4c064c812602267071e004c87c603c661b1803190e8c068cfc0a30323209180119878603864343014338086070641830103307f405f4837a017a7867a027a403d03dd30774037486ba00ba706740274863a003a6063c0f6905b406b4f815a065a412d002d30d1e0734819a069a705340e34821a03ea61ba80ba901d406d4f02d40cd4826a006a61ea80aa90454051ee023c00a907940394c36503a521c3df804a078a418781c53021e041e808a070a706140214800f00f261dc80ec90fee07eef03ee0fa483d206f7607481d4906a40ca4e01480e4905240124c1890089200481f89f07c405ee86e202e2603881d8906c402c4e19881e8907440344c351007ba0a880289e1c880c8902440044c3e101e1207081b09c06103a120d0805098642024240213e1e080e090eee0e04c1810081200081ff1c1fe017e203f01df18377037c40be033e3c13e003e21ef00ef181bc0177415e005e3873c033c409e031e304780cee803c07dc7c1ee036e20b700371875c0277403b83dbb83b7025c402e03ce307380d38829c009c7871c031c408e010e300380fd883ec01ec70dd805d880ec01b761db00db10d6efe05b019b100d80f58c356015621cb00cb1c096011620adc1f3183cc01cc416600663c3a601a6219300931878c038c405b80c63868c0737419b8146301180e18830c010c7c106009ba00301fd1863703f4411b801bb81f406f4417a007a30fae0ee88374017478674027441eb83da30d6805688734033470268006887d401d461b5001510f28f83940194434a014a301280e288314011470428002881d707e461b5c0f9103c80dc8f01c80ec8836401646199001910f480748e06901a9105480648c0920112207101b11f02880c88804402d760e1006110d080508e02100c1102080408c06b83aba0d5c0011e055c07e10df00caec12b83bc20de005e1c33c013c201e01ee183b80057435c3f05700f2e83970738604e018e104700070e1f600f6103b0032ec36c016c21a5c0361e0d60196104b00f30c1cc00cc21a600a61c04c018c20460086183e8029740f403743e0ba01da1012e0e2ec18b81b4205a009a1c3d401d4206a01aa182a80728408b80943c114001421f200f2181c806c841a400a438248004843c401c4303100d1082887c044010ba1c200c218108020840f80178380f0027041d80358305600660823000307801707d041e800e830da005a080d00750706a002a08650079061f9c0a4101200e20f831001104108000830fc00dc082e000e0706c007ce866002606079c01810f400740f03400d4082a000a061c8005010c800480e01001b9d01000200c173810020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8707bb825dc38f11565846682ab232cb0c9d052e44596190609dc8f32c7e941ac516658643825da34cb0a7706b944996133a0e5c8e32c25dc1ae60dd70dbc441963d0a0da88fd2c36cc10961fe08dd2c332c1c0d13a58514835441a6115a5878b82a5c1d2e0d0707438361c178e0e4707eb86602314b0a9d06b9442962a12095c8f92c2ecc13660eb305f98749615160d728a92c33ec11651925846484496221219408f12c54141d011625850082b24120e0bc70a12c3a0408220a288812c27f41f491fc5859c825d411411bc585648209c1e4e1cf105144671614020ac905988211c188e0e47068383c1c1d0e090705e38349c14ee0927054b82f5c1d0214010e22828a4172a09090eac4711615920bb306b88761413521785850e822d41f2a0d728ec2c2ecc1b520e5d068a85dc23d0b0a1d06b945a1630720d628d42c332408320be905e44521619920db306f28263c132209f88d82c3d943ba1130586638341c1bcd150585648241c110e0d0706438211c34011205840e835ca380b19a107a44501608021cd905fc4401616ba0db307c18210c18c513f984cc83ae23bf31b4907ee457e61ffe08b307bd8332c1fb60e3b079d83d34113a0f2c8c7cc3a1c17ad10f9870883a023ef3095d074e828a236f3099d04ae44de61b660cb307bd823ec19960ecb04fd8281c13e60e728e3cc382c1ae514798664827ec1ff60ccb04158396c16d619b88edcc79a4196515b9853d8318a33730bc9054a820d23d7318d906d945ae608021f91064044ae6168a0ba48e5cc241c110e0d07064383b5c12ee1ca08d9cc3b2c16f51339866484ba417911539876583b6a32730e7505d6444e61b660d230bf0868e62aa20e72891cc2c6c117617e105fc460e619960a7a881cc3dec1df60ccb0415829ac18d615d989d482e2233b30b5d079e834f42db30cb30d6cc66241ac512d9870982af239b30c2106fc4536614260e728c6cc3bcc139910d98594837323eb30ac905e38349c14521d5986ce82d4413d1195986d98232c13960ccb06e583dec2f320bfb08d4461661ce60f93064547e6614d208348bccc2d7414f60f7b0631835f41165199985ae836cc3e320c6306be8308c11660e7307bd8332c13f51f1986d9829ec12f60ccb06e5827ec19f60e7307c9822ca2c330db304658272c19960dcb053d83dec17f60c630df4c22cc1a160e728ef4c39cc10560ffa8cf4c359c27a111e9865987ba6127a09dc8b74c2a3414191ae98429879a225d30b5d06d9829ac12d60b6b06658372c10560a7b07bd82aec1ff612a888b4c384c13b91e698209839ca2cd30db307d5821ac18d60ccb06e5820ac13f6097b077d866a227530cc907f4837a4179119a98631846a611660cb307c983dcc1ce512a9865982774127a0fe306318348c1ce5172987f1839ca36530dcb055d44ca61eba1851045187a2232530ccb06e5822ec13f6097b0c48448a61eba097504508280c1719102987ae82ef42b9117c9820082a8413420c808ee4c384c196515c9843e8382a33930a01055182e3417160b210656835d2399309b90682825e414f110c98209827ca3e9309c3072c823e236930f5d043c82ff41371154987d882f223293098505c28323c187209b88d24c2614170a0c8e8e24c372c19f51449845d8277230930cab04d58332c105608bb04fd835ec31211589874a839ca331310f1067d4462614a609dc8f44c380c171516898e44823ea35130ccb07bd44a2619960b9a8e44c3b2c1475148986e18382a31130e470dd883a1c103a1b0985eb8357226130c870413828a22a130d5d040e85dc222130c8707634782617660bc705138341c1b0e0f17076b82ddc116a0d5d04ae8207421611df1856483ba43e6208b5040e83a5c1aba0d8707eb473c61b3a09e88a78c277431e30f4306b1443c61b96097a8fb8c47041451177184ce835ca36e30ac905d98209c192e0dd704bb868c41452095d077482e74116a18718505835ca20e30911068883dba2f630c97045a46ec615920bb304238391c1a0e0e8705e3829dc17ae0a2906b982e7412b918b1862a835ca21630d8b06b947cc615920bb305ce83ba41ae608b5053b8341c1e2d1e3186438375a2c630b9d06b9468c61bae09770a008357228630f5d051b83edc1fba17d18559827f4136513d1873c82de23ba30a0107ae8226413ee0f4f065782ebc1c8a0b610ca0826e4190e0ba68fa8c318412c20e808da8c31e42c011351867c83ef416f11551855d865461b960bfa88a8c341c1dad1e51850083b5c34420d070530835843a21185184ce8228c17191f9185ae836cc11961e910ef04764616ba0db30535843843d230ccb07c18210c2901129187ae83af41b7a09b28c48c54842a21109186848295413d117118a5083aca36230f0706b344c4616b20ab88e88c241c1d01151185ae836cc242208430bf084c841ce5121185ae836cc14c6096307c187f8618960e728bf0c2d741b66084308304778616ba0db304658272c1f960ccb06e5820ac14f60bfb04dd8698221c30b5d06d9829ac12d60b6b06658372c10560a7b055d83fec34c3152107398312c264209630830c388c13b91fa186ce8307414511ba185f482e4410611da1820c83b84186119a1866383b1c1a0e0c87053b8375c3943140104ae452861eba0d8304c183f723e430cc906d9837241ce51321862582d0c1ac5152184258348c12c5112187b883a023c430ded04a68357234430f5d076b8375c1a0e0c870483820dc1d8e0ba707ee8232413061ec107dc447061a0e0bc68f60c28041eba093905fe83a04198208788c60c2aa41ab910c186838321c120e0ec709a0c3a041e120f488aa0c321c328309770a0084e023c830a01076382e9c308208c90660826e230830a01044383b1c1d020b0907a444e06148e082706eb8660616620d310564825741aba0ae90754828a229030a7b0531462061fca0c65041a47c06159209a707d38341c1d0e0bc704e3828a412120f488b00c261413f11a018413848061a621c0185a8828a228030bb304a582d2c1ae5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa610740477ae14f60d628af5c25dc33d71e850d18447ae10b20e808f75c2b24120e088706838321c1e2e1a310875c26a411691f6b8493836a22ed70c53073946dae15920bb304d48345432d718a5052e445ae1b6609530a8983dec19960b9b04fd842341249106b86d882cbc12ca112a8dd5c35c41d0113ab850082ecc14da10cd0740835c411921ffd066386684143a0d07054e869923e570975069c823441141132b85648291c104e13a48c95c472c2055112b8689878ae19660bc50d15c23ec1d960d9a8e15c28041a4209210642440ae1b660cb30b85833ec1ac60dcb05798256c106911cb8664835541cd20cb30b85823ec19f60d6307658372c11860d2b075583f841fa1154b850082b241a620b310728835442849124b8500834c41662092107a083a023f170ccb04cd45e2e12ca0a1307f2827123b170e470c7c8357233170a0106a6834c416620951020883a023917097b0b858372c10a615248f85c35f413b9170b86d9829ec12f60ccb06e5827ec19f61db88f05c3b041d01160b8fd983d74176609a305c282d541daa0d4f06278223c1ae60859053b839dc1a0e0f0704d38259c126e0b270473821e413721b49054782e0c1fb20d13075e83a3c19660f7904a983dec140a04050665827a4173615328fd9c22fc17660cbf06b9839dc12ee0f07064382f9c1d6e0ee705a28414c2666100507df82d7c12f61c490a8944cce159e040f0d19454ce15920cf107b483c941ab20c848d19c332416ba0db3076f83e3c153e0e3f052f825941a26151307bd823ec19f60ccb07658372c14d609fb06cd8356c14760a0704ad82f24350a0a7105f2820d41f8a0c95073982bb413e6082d059e8230c1769105387ae82424174a09a50481820ca3b270b5d0441822fc167e0aaf05ef82a7c1c7e0a5f04ee825941a260953045d86a241665131387bd864a419f5151385328254c116511138b8182844188e1b11067c4484e14020d3104238341c120e0d2707408382413d113e386c9850c23bc70ac90db88321c1d8e0f490674823a425c7095d045a83f5c1b0e0e968871c2afc3ec70965054f45d8e152e0e87072344d8e1a8613788eb1c332414d6178d05c882f223cc7086d071f4598e28020ac9053b82ddc1a0e0d8706638389c144e0a290788835c41b52085d04644468e19920db307bd833ec19960dcb05358246c163609fb04ad86a1417920c790c4082e441ce60d2305fc4588e1592090704438341c190e0cc7076b8209c119218d506ae44f0e1f7a0bc28ee1c6ff4126a0a0105648630c1d02088706438209c20060a288c61c280415920f5d05d98400c14520bc704138309c144e0d07064383a1c1b0e0cc704d38259c082e08d7076b828dc1cce0b77073c87c0c11920d5d07b883d0419820a0b048e82c543e921df88f81c39b436051703850882cc236070f5d05d982dbc122a085906b9821e436920fdd075e823e41122091d09324400e1c2a0b6e8ffec232422121a308dfec705414020ac905d987af41cda0b6f09f6846f41d02090705838221c150e0987068383c1c190e0e8706c38389c134e0967078b83cdc17ce08270533825dc13ce0e37045a828a41cf20f9506b98287434b911bd894e86f323d7b0a01056482ecc2baa0e810aee868f414520d7104648331c1d8e19a106838321c1c2e0c970eee822d2347b0bb305e383f1c1a0e0f07078b83b5c122e08b504ae877761b160e548aeec2b243eba0a290db882f1c190e0d070763879041e2e1bed07a447d7617660d7104648331c1d8e0d070643829dc192e17850d184697615921b9d04548407413720c5906bc8264c31c91b9d87ae82de41b520c5907c483f74168a0e39081283ee2253b0a01056482164343a0a2905e383f1c184e0d07078383a1c12ce101d073383d0427a11a1d86b883c44203a0f070633867a2203b0ac7044b8252437db0ca5045a44fb614020ac90cb68341c120e0bc706538219c1d020a29073c86f3410b20f11079c82de436920d6707838369a32db0a0105648331c134e0967078b83b5c116a1ead074086f3410b21b49079c82a9c1e0e0fc70633873323d5b0ac905d982c1c110e15d507838321c14da0f47048b8209c19120e550514825241b160aa9072e458b61592090704438341c190e0847041382cc412220a288de6c2b2410b209b904d38369c1a0e0f0705e38219c1ace1ccd8514839e41e220b788866c2b24176608870e5c8321c153a082704bb868c43d0a0a288b26c292c12a6124d845983dec19960c9b05cd825141249178d848d82c6c36a1138d820083a841b420c808cc6c43c41ac5118d82008332411960a6b0946c4f9419011c8d876c85212291b0b3d07be82772211b0c95073947c3614d6096b06658372c18360abb0f0a83ae2221b0b5d0b7a825f43ee91a0d85fd87e92241b0d87071b85282281b09a705d383e9c1a0e0c870743829dc1bae1a31043b8435223eb0b5d04be827622deb040106408276415960ecb07f5463d61e460b43063147dd608020b5d06408232c159609cb066583b2c1b960a7b07f582fec13b21fa507be8258a20eb08cb04e583f2c19960dcb0415829ec17f609bb0fd2853c22d6b0b5d06558779419960f430a24462d608020b5d06d983b741f0608430531829ec12f60d7b06658372c105608cb050d826ac19020eb90520830c22fab0ecb07cd46f5611960ccb0715477561fe20bc88aeac2b24120e088706838321c198e08270d188232431ab0aa90514443563e4a095c8faac241c110e1cb906838321c1b6e09770f92868c23cab0401065d83aec13760ecb05e5820ac1f360e9b07e583204128a09f1071245656362a0ab88ccac3a441fc20bd08f4ac100419920b5d07008290417b20bd1067e823f412d20f2c8d8ac100416ba0f5909888277427f20c808f0ac2d741e0611648d0ac20ac242b09bb04ee47056148a0b6e8a0ac10041ffe09e107208310437cb09ed041644f961d220bc88ef2c32ac13560ccb0415827ec1af61e648d72c28041eba0899064c826e231cb0bb304838221c1a0e) (ReplayFast.packedGroup 6 0xff108dd4a90619920d45050482f141d920a149a20c2d741b660e730b1d8332c1176184704ee832cc331213209dc0c2d7413f60bfb06658372c14f60f7b055d847a41ac5298189c0844241e91218185b482f227d0309dd0611839ca6d030f7b067d8332c1b9608bb04fd825ec700209629a40c3d7417660a4304a183c1261031fa50c6d83f127e0309dd065d83b2c1fd60f9b1580c27641e49330185ae827ec17f60ccb06e5829ec157614f09480c840432ca0ccc9080c28041eba0e2d0516821f478020da90460810341f693c0185d983fcc1d25340184ee8308c12c5380185ae836cc12460a23073984c8413b91bff866c8277227ff0a010681821e433ff0fb9042c87bfe1a420e808b7fc2b24277e0a2905e38289c1a0e0d87076b82ddc1aba095d0eef82eca2aff0c8705d386b9222ff0f5d0b5f82eca2cff0ac906db84afc3ee11c7f87ae82ecc13660ab304fe8278c15160e3289dfc2804110e0ec707a4823241c1211208b5fc3b8c13c60ab2895fc2b241f6e0c7706438361c1bae0dc704ae833a41e911d3f850086dc4190e0d47076382e9c146e08c904788330437bd183f855983acc3fbf09bd06c945f7e34be0e728defc528410f113df8c60823223bbf0bed0616835cc15160ab28f6fc3da4145116df8564822a424ed12df856486504324a1de30643828a42c5a0ec705e383d242abf0d0704238492a22bf0d9d052a848141cb91a5f84618358a24bf19410c9286ec4190e170306a3823c22f3f0ac90c9283d241952124b0ccfc2ecc1c8e1bb107438282c3611129f856482ecc3c6e16f706b9826741cba091d046b8335c1a0e0f0705e38311c2401161f850083d74108e0a4706838321c120e083705d383ee410f20c59042c83f7412720e808f77c221c174e0fb9043c820e423d514ef8d478258a31df0b5d06d983d8c11c60dff07998292c35b1156f878382c1a32df0d930559445be14ee0b7706838361c108e0ed705138660230df040107f28284c19660b3305418220c12a60d450bc587abe1b8a094105cc46abe16ba10af0659822cc122611888857c44bc16b91f2f862983bc4166609890662834922a5f0b5d087d844be11060b0304ee458be14ee097705bb8341c190e0d8704238221c144e154a8de7c38a43c9d13cf876b82f5c1a0e0e8705e38391c2a9516cf8d478793c19960a7b07bd8318c219f0cb306a182f8c229d1b4f856482ecc143a0a0b0ccd828a2229f0d150cbd4793e19920b5d06d982ecc14d608bb04fd8381c179209dd07398265412160f930645835cc1a3a0a1d072e46a3e16ba0db30a87839cc13f60bfb06658372c1ef60abb0f85822ca2a1f0b5d06d98308c1a1609dd0c5b822ca241f0ced04f94703e1b660b1b04fd839cc1a460e9505fc46fde18b20fdc89fbc100419920f3106588371223ef0cb30d15837122def0bd709bb83a1c12a20e470698463de174e10b7064382d44148e0d3089bbc3b5c17ae0d0707438391c1a620b3105a88589224ef0aa90ec582cc228ef0a4b055f461de166219c5042382c2412a20d0705c387f122b6f0f5d04d183f74170608370683824da256f0a010708834443c4918b78d44822ea216f0ac904d382e9c1a0e0c87048382f1c148e198b0514478de15920a7704bb82ddc1a0e0c8706c38211c110e0a2706988662c38011dd78664836cc13ca0d4488ebc33241ffe089d0434835a410691cd7850983f1229af1fbb06984635e19920fa90fcc47d5e19920db307ff82b9419aa095507398105419e60fe5077982bcc34761f6705fb82dd417921c170a4b836242a2e040106648320412e20e2104b483cb41e9a0bcc8a4bc10043a2e0c8105f882bc41e9a097105e64745e1ffe15178f0b820b4136a0e4c8f0bc10041ffe0c4106a08639a382f04010ee38100419020dc10200833241ffe0d0104e082dd417920be105b483c74165a10e707668639e1fea0e4c8873c26241f411f6782008293424ce0d01070083f84231a0bb505e885f2412e2082c8933c1004199214a70f5384e9c19020f61047082f42274f040106648240417920c690a1347a9e08021dc705da82e841d12082c8a53c100419921d27048082724176a15f90f5c4749e08020cc905e483204278e1fc707a683cb412d2142785e8839041882082c8fe3c1004179a0d4104e644f1e08021dc785c082104105919c785ae831ac2cd2082b06be83bec11651cc785ae836cc1f56086b06358332c1b96082b045d825ec1df61c0704594791e2db60c470c4483c1c183a0d110fb54611e16ba0db3045d827ec29f51b878200833241e620cb107624661e1b66099b06cd8332c1d9608bb04fd823ec3c0d18878489878aa210f0b5d04fd82fec19960dcb07bd82aec19661d7b04594781e21f60e728b03c257422a20bc68903c5bec08011c07868583e4c3dd20c628803c2d741b660f7307f187c2c18c51dfb85d9829dc15ee131a88fdc43341d3a1cb88b7dc2ec41e520d8105c4473ee1c8e1b9a8a7dc5ca413b918fb84e082da221f70b5d0659822cc12260f9304ee475ee12260e5304ee465ee143a0e0a88bdc36cc14f60f7b0659822cc17c60d0b07058350c18c51fbb8fa8828022f770bb3064b825dc383608b48addc3b9c1fce1bda88ddc2f9417911ebb856483c5c1d2e0d0706c382f1c1fae1f78885dc7dc41e2d1f3b86d9829ac16d60ccb0415829ec1ef60ffb0df48258a2c77141b06d9468ee1b660af3067985b6228770db305858222c1166198904b146f6e168a0da489edc242c1ae51ddb856487824145208550ef884b8a2db70a01069882cc41ca210f88a6dc60e412c518db8fc5827ea21b70f5d05e383f1c104e0d0707838321c134e08e705f383b9c146e09b905a28316412f20da507ee83ff416091b9b8500834c42e060e5107404666e10aa0d51045a85d8c1a611a9b86d9829ac16d60ccb041583dec1ff60cb30d74822ca26370b8b06b94746e178e0a2706838361c1dae0b77090d4686e10a60e72890dc429417651c1b848a835ca28370a7b07bd8358c1ee60cb28bf5c28041ac2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac905d9828a436e2167f05e387824190e0ab3068383b1c11ae0ed704648357417e60c2d048e4ae661592369906438cac415520fed046482b1c1b8e0f0706c3822dc18ee196e9b4cc3b1c196e0fb704648c7a415652299850083d74176608870763832dc1f6e2b2107408232415660ddd07f98c34276330ac9064b8375c116a0ee9052e4b4661eba29190559837741b25291985648ac8442220c87046482aa46561261985898483a74330a01046483d245dc23451120c824841e0924198500834841911281984b18322c374a0a7a9ff4c2e4c1eca3f61079f887a277d30ac907a48331c1a0e0bc7072b82d5c145208cd074e826b263d30b7106c9487a65e120e35069a8c62455d126e98464888a41e912ae9856482ecc1ffe2d6905b683db41cfe290907a582dfc65e2095f11b48294c1b7e088907a48f084135923699790825941d3d2d69850083d741ffe3c69064c82a641f5e0f4b0a00829bc1cee32f10783822bc17ce0da49e34c2d741b6638c91a1483d2c12961401053b839dc12ee0b77068383c1c190e0d8706638259c17ce0eb7044383b9c144e08c907a4836c45dc222291d14829fc19be0d0f1eb08b7841ea60e7304df8277411760abb06658372c13360e5b053d825ac1ac60d4307b982bcc1bde085f063283f141b8a0e99061282be4106a0b110d4282d3a745332f11e148294c1cbd2229996482b2278532f2104b28ce2268530fff16e482bfc65e20d5f177883ffc14a60bbf044483d24198e0d0705738379c25712dc985d98352c1c960d73053b825dc1a0e0c8706638269c110e0a37116483d2265933de10c2048b261ffe0cef1664c280437be14a10cff4e3261ffe3f49069f83d2c157d3f4985ae824cc65e2254906be8294c1f2609631aa48b52614da0e3e9aa4c3ffc4611254985ae836cc1ffe09dd1790822ec19760965066583b2c14f60b7b04b18342c15a6092d04cf8252c28020e7704bb83c1c190e0be7075b8221c1dce3389878f82804168a096f0add8414c1472166307404c6261eba0bb307ff8378c19fe0f4b05ff8cbc411be24890536831fc4be20f9e9244cdc2414a60c7f044483d24260a0ba49784c32fc761137099790825941f3d3b099d0483ffc7a120d3e9184cdbc42e153d098536825b4157e0e3f12f882a7a52130fff073f829b412da0dbf05bf897c41d3d3a09856482ecc1ffe31f106b682db4175e0e7f052e8375c190e0ec707db83d2473e2095f0444836fc1d3e25f105bf8a04414fa2b2092f8c25946e4139f199788ef4416fd31f187578d1c44de231109778cbc846de3096504cf49bc645e20abf0fb18bc8265e30a651d5048bc669e20e53055f4b3c614b20e809a78cddc4157d24f182008f684271a0e650618832e414820f989bb8c36cc14a60f93073982dcc7ae1237186b28f6827ae30bb3052f838fc11120f49066383b1c1a0e0c8705ab829dc1bae0d73054e83e5412ba0bad0586877ea68e3093306d98a244104a3d61073982dcc6062203112e888ec471612bb186438221c249523b197188d6c44f220f489ad8c280415920d210704828a415520ca919588321c174e0a370a5083ee265630bb3064b8375c12ee08b508588297271630fff05278ecc414fa0f5319088844447a20bbe9d98c3ffc5b422de1075f833bc16222e311498825441c61293184238587c1a0e08370a504b8c614020f5d1a3083acc156609bd04c1852846422083707408341c1e6e30d09818caf4440630bc704138341c190e0db71de8ce74456412bd182078f74267a308c911e8cbb841e913dd198888be4453a225d193c88232273a3098307594a74614020f5d106883d24198e0ac706e3884441a0e0f0706c383774120e08b7063b83a04156630d187b88364a41a32751053e8e24464222ee093a8c2b2416ba0f5d04ee8b6841176092d0665829ec12c608231a28823a419d21dfb068383b5c1e6e0db7052e83acc15660c2d0fef4d14614020ac90514832241ae20f470ab783a025f23279116c883d224f230cc706e38341c1b0e0837063b85c425b230cc9056482d741c120f090514838a4712209dd045d82aec19960dcb072d825ac350a0bc9044a86204153d389187a9838fa51230a011408829f456420c8704138c844422208c907a48d4441d020b09052f4d44615920d7105148242414bd311187ff834fa42230f5d06638371c1a0e0d87041b831dc7a41321187ae8241c130e0d0706c3836dc1c6e3d209408c2d741b6609dd045d832ec19960ecb053d82dec12c60d0b06694f78612122c6096f0c2d741b663d6107a9839cc13ba08c30b42822ea5dc30a01056483c2444c13ae1856482ecc11920f4907b8835c4145208e90674822d414ba20e18505824727ec30b5d04fd82fec19960dcb053d82aec3e1609629eb0c2d4c1aa62da09ab0c280415920a7704bb82ddc1a0e0c8706c38331c110e0a27046483d2444c30e8106848b1861ae20a289a30c28041b6e0877063b8341c1d0e0d870483820dc1f4e0dc7074086f7c198208c89ed0c4e3415712da185ae836cc13ba3ea1045d8342c29b521a186c8834327d430b5d04ee8234c36720cba9d50c394c5e412aa185648241c110e0d0706438331c104e08c907a482dc41a120a289f90c278413e92f219560836ca6e430a5304298f30276430f0907404ac861eba0a3707db8f4861fba0eb304de82aca4a430fdd0683820da52430c9d1a104c4861eba0ba7051b83edc538214a107ee83f4c1d65322184528355416493c2185ab8b0861a0e0cc69a10c581c15920c9d0e0283c241a1213ab05144bf061b2a0fd90f208321c14ce0ce7064b83414116a0a79070a87c04399129c187ae86f7c29420c7d04d94bb06193a3b409b60c78c414b926c188b785bdc24352ac19e6083ecc62820b5c9e60cee0468812cc185fd839ca698316f706ae49306119609cb06658372c14f61a0d06b14bd0619920d290494820b276830d4d0b7b82572668308cb04e58332c1b960a7b05fd87e9412c529418f8c853ba628309dd0d478536c11752e4186648a904249a) (ReplayFast.packedGroup 6 0xe8706c3820dc515b0fa7063b882b61eba14a114e083acc1f72090307ee4acb65fca08c9066382b1c1d8e09c7068383c1c190e0e8704838219c1cae0837053b8249c1ace099706ab834dc116e08f705238325c1bae0fa7045a83c5421c60aaf055f8c734602a0fff14e648f361eba0bb304d1833e416f2040b09e14a7366f2a099e98e6c90e4109a2e8d04c282e1478aa30351a1a823d47d1a3f4d06d48c334669a098f0488835ba619b0df7048883bda7e9b0bb3050e835cc18aa0e7914fa839ba669b0f5d04d1836a414ba32b105708347416e6384d065982f8c1c162c4d07378223c1f86162507de820e413712c4d87ae835e41d861df89c26c36cc1ef608fb067d8332c1d960dcb07ad827ec1db6097b07398c63410c609230d4782dd41d6a0df498c6c3d0c1f4636d49f46cebd4193d2e8d85ef82d741b663e0d07b182b8c18e60e0f0517821cc31de0cb306a183dec11f60cfb066583b2c1b9608cb05358296c1d56210d06d4827bc1222217504a7828544429210d983a827ba7c1b0edf059f82d7417663c0d050e835cc121628b49e06c2d741b5232b1057082dcc7c7208dd0cec8f30422f60ccb07ad8cfd457eb094d051f4cfd608020cc907a18f3d419c20b751b408772253eb0ac907ae8268c143a0ea9183a84f0c16f13af5980a8de5448720bdf127a4f3d61ac60df50a9c839ea49eb0b5d06d98c4d4576a0f630571831cc1c1e0a2f0c77832cc1a860f7b067d8332c1b9608cb053583aac13de217582008280460ea0da9057083c4412220e8104a783b04350a0c81061882e041f021e2a983ac2b2417660a1d0754835cc19f20c55073c4aed6167e2ab5195882dcc1dbe36151f1c832cc107a0cfb06e5825ec1ac60d4308a78a40413252ab585ae82ecc143a0d73048583e5418aa20b5145acf30411ba35a4905ac10041fee0ccf05f78e69418be0d130738832cc1ef60ccb046582c6c33161c8d06404c4d61766098505c28235478aa08f5181a8d0d477aa098f06b78df5417dd343585d982c7c13de37d504a74c0d617660aef048f8393c6fab0c5504888419277ab0ac913aa8f3541d520a5d19588347416e61a8f1b6a8332c14f60f7b08678218a6dab0b5d06d9822ec13f60e070c2c8277279ab0bb306d4823b4143a0d730485831541cf20e6f068984d8c19f1275587ae82ecc107a091307a183f7462aa0da904768287427b6137898aac2b241d5232b11d2a8453c159a09929d2ac268c1f86091106bc8652278ab285506d4841c4109e0c9104474a15617660a1d060e835cc18aa0c1e9bcac2ecc1ffe0f7f047f83f3c1bbe083f194a82614170a0e1f06778293c18aa09110718835cc1b520e050205833e2652b0b5d05d983ffc742a0f7b067d8332c1b9608bb04bd8358c12c63915046e83d0c79820ebf06778242c19220d73070e836a2722b0bb307ff8f8e42fc20b730c588387a6c2b0a1304898f8e2742b0cb304598244c7fd1221587bd833ec19960dcb05358256c350a0834980ac3ffc109a2439069f4bf9615920db106b882aa416e208a918888100416ba0abf18328919412ca296519728de94196a0ab50689832cc2d120fcc9972c2d741b660fff07b18338c15c608730659823ec19f60ecb06e58366c14760b3b04bd837141f9a0bcd046a827b415ea0ef506b14a59616ba0db307c18210c1a260cb3067d8372c12f61005043182e14109a16df072749196173e0d9f064f8de9260cb040105ae834641e32106a9bd2ccb1459f224a504a687d8c6d4a39a511528d696159e3fe9119c4e69619920db3057282794113e0d1308fb4da96454a0a9f051f8244c1e8616d89152c2e141f1d3ca5871f828fc391618f09252c28041eba0bb3106c8588c1aba1a311490822d41d020ed704eb8321c48720d0707838231c174e0a37065b826dc30820f49043383d9c1c2e0f97052b829dc1ace0c57047b8906412420b2112e28e714107a0fdd04c9861441caa0d73065183c14131a0a790a4483dd24b8b0a65052f4e7161dbe0f5d1d428d7e4159e0ddd10028103c14660a791a7c4cb1608020a010664836cc109a20d90b1183574346216df045a83a041dae0c87078a890e41d820d0705d3828dc30820f49070b8295c14ee0cf107848348412420b2117c28297c1c7e0a6504a98544c1ef60ccb05cd8349413ca0cb11d428bc125f0b0b5d07ae82374107a0fdd052f838fc14ca09530a8983dec19960beb05cd83c9430a20e55077c822e413b13a8585d982e1411aa0ed50d2482a3c18aa09b90689835cc1d320b730cc383f125e0b040f066482d741b660a5f0532838fc12a6151307bd833ec19960dcb05358326c17360e3b045d827ec12b60bc9069283c9413ba0945067e83cb410d20b1d0c40839ca400b0f5d09a882ecc1cf20905062a826341ae60f75081483b0c1c1935f985ae83d7417660fdd04c9829f430a209dd06b9822ec16e6114f066586a3c1a8615b8967cc35342dbd34f992dc86dc4190e088706a383b1c174e08c90d728a4845af23d790ef18e964157d3d7999ac82afa5af30ac91c3c85e7c6cf20a29137482ea4277e2e79909c823c26cf30bb305e38289c1a0e0d87076b82ddc12ba0d5d04ce861c270f30ac905d98778c14520bc705138341c1b0e0ed705bb82574133a0d7305b987d8c7c7125b98564836cc1f922e59106c8588c116a0f15121c82324155216df0d188321c174e1ae5149089f64157e0f8f0fb182a7c1c7e0d131f1c86a6c1f661a85081548ce6129a0abf051f87d8c11663e39067d8230c3319213984c0868ca7c73294117904b8e614020b09069083c141ca92a3985008241c168e0e8105848e8641ca9243985d98331c1d8e19a106838321c1b160a770cf549f6614020ac907ae82ecc11920f4906b882aa416e20e8106ae868c416120ed706438341c118e0cb707db8ac84178e0f67070b83acc5a320efd1d0c825cc1ca920d985648325c1d2e0c8706c383b1c1fae13de99acc28045cb21b710b3f8321c1a8e0ec7114c82324150216ff04784b96615920ca904d487ff274b3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8706eb8f3ca7be70a771ab08341c1e1239f3866383d2253e70bb3167983d24198e0ec706838321c14ee0dd706b983ffc79e726fd069f4b3ce14020ac907ff83c241d02090706838331c1dae08c90554865941a7d2b7385d983a2c6ae52373850083c5c21820c969ab9c280417663c7307a48331c1d8e0d0706438241c16ae0c970740822d41b1619389e39c280415920fff078483a04120e2aa1068388ecc198e0ed704568232415520a5d069f48ece14020bb317998341c198e0f1707a4822d41e120d8b135983a026d6727d3188849ace160e0a87155083c1c1d0e0f5704ab8559269670a0106db831dc1a0e0d8704838371c26812f3385008241c1cae0b570740823341e120dac9e99c3d7417a6216d151983f7272670837051b838dc1a0e0c8706c38331c104e098719e84a8ce1126331d0559488ce17660ec710888321c1d1617b09c19c3d7417660e8b06c5884441d660dfd05d649f4e4bda084d145182ecc4b3a362305008a7f416e60a1d1829833c472060d4d1152822e417be0aaf045f83b7c6f260b5d07ae836cc15ba0a7d07ee820dc1a0e0e3f078b83b5c5b2608b5052e82c241e2a0d1d052f82a7c18ca0f5319298332c14f60963061183df41ce60f250bea837ea64a70b5d06d982e6c13f60e070792839cc1efa0c8a9829c3d741e92377d12908331a6f270cf1045f83b7c67252b93883a82d7267270b3f16c98e64c153d2d93850083a0468c234ec9cc9c3b0416120a5f06328880a7d270ac907ae82ecc565a31111c51826141b0a0b8505ea82d5411aa0ed512f68a28c4b3a211306db83edc18ee0d0706438361c106e0dc707ee8232414fa0aa91958825cc76c5211386a68280419920f5d0d248223c1dee0b0f04c78794469da0e810760820e46ec62f6307ee8aeb4106e0c37051b828741a0e0f07064382974198e09a7075b8209c2f760d1d046483d2413720d9506d88bb8419e20e990e3f82a3c17c6090d07e28266c19960b2b0535833ac4d452f63853e8d98a6ec7381d07698e74276c7366306db821dc18ee0d0707438361c1a9a0907041b83e9c1b8e088f166483d226cc70a01066482b247546377d0678835341e1e0ef705878263c3ca209831a768c6f41d660e81074382e4c1fa60ec104e383a3c11923b6d05548372c14ba090d0455825ac1dd60d1d1351c314443013aa386b882324198e09c7068383a1c106e0fa710564e28e524628a386b88aab261470f5d05d9825cc703a0ed306c58262c18aa32b10759830741bfa0f7506a6833441f19292385d9897b4109a259d15118d88e12e6381d07698ae62544738bd053e8ddf419e22c7d020782b2416ba0db31c618238c19c60ae30f288260c637a0e8704e38309c152e08770464822d469da0eb3055483c545dc20fd305cf8297410fe0f5f068e831941a4a0d2d062d820ac1a7538c385008830c161233fc9061c280419920b5d06d98a7f416e60a1d134183b7414e6082f066e8401416be0d9f053d839ec12f60d7b06328332c1d960dcb04158232c14d60deb050d826ac1792089514c18260c637a0e87058b82a5c10ee08b51a7683acc1caa0e8105c983be41d823b6c94c1c860c1a9a0e4e90c1c6a1449e2138d046c862d24d070cc906d98b40c15ca0ee504f28317c113e0c6504c18c6f41d0e09c7043b823244a060eb306d882f8c17260dc51c6e834925a070bdf045c8b80a4a0717d107ae4e40e1e120c9d07408297422a209069701caff41d820f0911018297c18ca0a9e9101c36cc129a0a3f071f8297c66021e51073982974192a0b53068e8be741a46281895fec280467fb0e8111fec241c130e0d0706c38269c1b6e20ec94fec2ecc48da0d7305b8829dc584208c8937ec287432c93afd8664836cc14d60b5b071d827ec1c0e0bc9073982254163a0c8b07968248c14e9377d850082ecc1e920cc707638341c190e090705c38385c14ee0c9706eb83a041ae608b5050e8297412ea0c8d045087f141a720e54963ec100416ba0d19058c83c645f7a0cf1195683d225f7b098318de83a1c138e0a97043b823241e9208b50759836c4154a26bd07974c6f614020a8707d383a0412720fb8935ec21dc1d6609b305c982f8c165e322106328b574173538bd82008280415920b5d07ae82ecc1fba2bad041b830dc146e0e3705b9828741a0e0f0706438361c198e0967078b83b5c1b6e08e7048b83adc104e0a6704c3823241e9208b5052e8bb841d020db10454833c412420b09078a8347438fe088d07608395417c60df304a68b8e41df20a79057c822e41d3230dd146e82c641e320f2f059783194178a0e251c6ec4a24133528dd859f8d57261bb0b5d06d98238c19c60ae307af82e7c10fe0d2d0632838ec5abb1f8b05e24d57617be0edf054f8857418ca0a5e90aec38fc14be0db31fce83d4c44ba0e7306118a06244bb0b5d04fd837ec19960ecb053d824ec12c60b7d07964fe76147e2f9d85ae836cc66020e7305a98edb41b96097b06b183d0c7e01259d87ae83774703a2bad044982874543a08b5198e82acc42222b2106db83d24190e0d0704138299c19ce0d1706eb833dc14ba114f044683b0c14f22a38998ec85b425220e0b0c7283ddc11ee0cf7068383c1c190e0bc7055b82b1c4dd2296d04644a876112e0c9707838321c11ee0fb709488453a703b0ac905d9825cc52320e8b0545822d4192e0e9706438361c1d8e0fd7046482aa414b925ed856488364116a2439046482aa434620c871376c2e9c146e3d6c9576c3c5c192e0d070643820dc46d934ed84838261c1a0e0d8704d3883b61c6e20ac9fb6c271c1b8e0e8706c38a2b276db081b042d8ac0266db2d6d06d948db6174e3d6d87db882b25adb09cb19a08372c12462cc094b6c3d245dc20e3290b6c28041b6e0c7706838361c120e0ab706e383a041e920f090584838ca48db0f5d05d9835cc575a0a7704bb837741a0e0c87079b84f8a575b0a0105d9835cc14ee0e7704bb8341c1e0e0c87066383adc110e1841159083d2476420e329556c2324655b0cc704e38371c1a0e) (ReplayFast.packedGroup 6 0xccb07dd4a39e190e31c69873c7194176520e79da386dc27ecf04010664820c4186209e106f084a3266cf08271cb348d9e18d20a509eb3c599428012d6785008dd1c1eb9256787a18ad6a72cf0dd71f134a59e16ce2b47070a8244419f12e67850082b241e9208c91d708b71a64cf0b611c534899e638e23fd13c38be9a68cf0bb311238297412e60c551663824727f4f08870fdd4be9e55da0c87056b8375c14020ac90bf58fa9c74360f491d708c41a734f0db7071b8a29a634f336d05a1893027d4f096d19564ba9e498208c306d98272c5726334106e58308c59812ca786b183d0c11863e809c53ce86c76f528a78a508c09a614f3a1b189d4829e6d8226ec9f93c3a04129a3ae09b93c230c730e0e729d93cb61c28012b279c8382572664f0f97052b83dd41b192d278500821841cc20e809c93c2534580e3fc69893c2534580e32269f13c2b241a9a362784ae826741b3a3b4705144c89e193a095d076b8375c1a0e0c87053b83edc604f0eb31ae3826ca7f8f1e211f0383b5c190e0d0707db829dc478f0eb31f63826ca5b8f0b7118834d71e1eba0bb304e982f4c7df531c7844385fac4dd93ec787ae82ecc15260c9307ee83b4c1ae532c78faa87eec2a8226ec9663c3854116934c785d98abb4116a0d1506b9829dc570e097697a3ccbec1f713747841c830e469f53b478af582eca568f0ac904138339c1452085506a8822124a8f0db7063b8341c1b0e090705e38371c67a136479ef9850024c8f0f5d05d3828dc37ee09b89123c821c10aa17ba9623c2ae437fe0401055c84fe447f53047853589a1c19960f430ef54de1e128a308693c3c2f1c104e2b8786838321c134e0db712c34b61e1a9a1e369ac3c2e9c4b0f0a3710564e61e135616b504158308c1af609629743ccab4460e0f489343c2d7414d6096b06658372c14f60abb1a004d21e08020c3107e88270414a13087864a83492410f0ac905d98209c1bae0977051487a1414b93307850e828a2460f0ac9048484c24624135078591821441ff1390785648efec176531078514838241d013e07856482ecc104e0dd704bb868c412ba0bed07f68cfea580f0ac905d9820dc146e0d07064383b5c104e09770d188257477f70c1d040e8cfee2c620a2891fdc236419013dfb85ae822cc19660a5308b44e7ee1eba0bb307e98374c7df70fdd0449835ca6df70cc9076f82b3c081e0bc8997dc28041eba0e39051c8d3ee59e20fdc927dcc6f41fb938fb841583f2c2f9130fb8b3f86dc4190e0ec7046485bfc3a7d3b7b856489cec109a1b7106438221c1a8e0ec7046483d24157e0a4b163d8f1ec277e0a2905e38341c1e2e3679045a4f1ee5d763fba963dc2b24186a08e91c5d828a4149a1e09051f4feee15923bbb045a8778c21753bbb8bcf8a4841592288b059f82f7c117e0acf02078d9e4145226e905d48b9e25d77098505c28e2ec6576179f07c74caee116a1de30ad287aec191e3b3b04474e2ee159208e9051482f1c1a0e0847092583e3a4e77313b055f4ecee15920a2905e38341c198e0f17046483d24116a289b178d4c4ee14960acd191d4f8ee13f6108706658397c1ef62fda951dcb26c0801323b8567822fc3ec60aaf11ed82e141f1e0b6f06a68497c122a12de97edc36cc196608b30d578284c67b708530d1c48f6e1dbe335b144582f7c15920e3f1fad8936c167e040f04a68746c36e20a29064382ea41a8e0ec713748b9e4119124db85a686dc4530219250c448aec27eb70b3f051f8722c794a0d6315adc230c7c71335b9ef98a48414020ac91bcd8341c198e0967046b83b5c11920f49068483c241452082706438221c1d020f41066082ecc129a0c9d124d829747236040b14354de6e15920bc70693828a41eba0d09074e83d2477d20cc706838395c16ae0ab7046683ab41c060f0d04f4842446235329b86e78c22c6e4208b2964dc7abc1389349b84368722a49370bb3048e865aa51370ac9048483f6421b60a28978dc280415920a2905e383f1c1a0e0f0704a383d1c11e20a8106444e46e11ae0ed71b0d4c46e172a0c32908dc21541b3a08b51b0dc297441c20bb29d0dc2b241f920e2911c58212c18960a4b056a83754622237eb055f4806e1eba0ebd07de821e26fd7338b176582cfc4b560bdf0557822fc15920b5d07ae836cc153e0edf0739827ec17f60ccb06e58266c15360abb107582f8c565608c906b8832a44b3a0f1316d5483ae2942306b13b5836c45c55276b856482ecc1b8a0fc506a283a64104a1bdf04d38369c1f4e0d07078383a1c178e0d6704e3821dc11920f4904d9832a4115234511ad8837cc50d70af905b74c1ae15923df31385890ac1ae20aa906548d2cc6ec60eb31e998a7f25b570fdd053e827724b570401078082204145e1f210467827ec17f60ccb06e58266c15760ac905ae83d74370e13f705f1822f413ba0a7d07ee8acac11920d7106548967256570cc7056383b1c1b8e0d0707838321c1b0e0a77047b8375c18ee362a9715cfdb41191362b87ae82ecc4a060ab307ee8be2c2522223308a7835ca48570bb304648331c1d8e0dc706838321c1b0e0f8707cb8295c16ae0dd7063b86dac116a3ecb050e835cc70660f0918514fb2e4dfa32b09765c280415920bb3041b830dc146e0e371c998341c1e0e0c8706c38331c12ce0f17076b836dc11ce0917075b8299c130e08c907a4836c41ae20aa90654822a41d020a5d1958822d41612092106c5871fc17c60df304468b8e414f20af9074c822fc153e0edf059f8c2025f170ac905d9826a41a2a1d25052e4ce2e5cb225ec91c5c2b241766348b0654826a41c2a0d1504648331c1d8e0d070643829dc1bae0d7307ff833bc133a0a5c9645c60fc1eb9348b9f498dacc7e16288b8f3182afa6117092f04368373a7e173df313858f42c1169270b864b88dcc190e0d710763823227a170ac905d98802c12e60c5515b9835c411920cc7056383b1c1a0e0f0706438219c1ace0d37073c8c44465620ea9060e88f3416dd200b85d983ffc1ae629f306b8823241d8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0706438361c1b6e0977071b85284136639fb075948ffe169a2de7179b4b7fe1aaa0a6506b2837e4280a0dd898ffce03c6c6d21ff844382e9c146e20fe9b7fc3d7417660eb304d983fcc73f60d73127383d741bba0c7d079c836e261ff0e8706bb483fe1f722d67043c4bdfe159208870b168321c1f92132a99bfc100414020e99042c83f141d020e7107608320262ff0a01044382e9c4c8e09b9053e821643c1609d8993fcd1fc1b65227f9daf8b79c477d2c7f867282d2268ff08cb07e58332c10560f7b04dd832cc2a5e14d89bdfc34841e7127bf84158288c24292bbf841083c92677f117f05ff48efe5a4e0ac919738b8bc76820c1d0423836743ee121bf8767824fc13be0f3f04b6839b414da040f0567832fc1d5e0fdf055f838fc147e0a4b1a4d8a7bc1ef608fb066583b2c1b760e4505b085bdc31ee2d8707b28e8fc107a0f43075a84b641d32256f131fc56dc10f13a3f9e1f83d4416a209510ee14f0fe14020d3115d78211c188e0f75068383c1c178e0b97052b823dc7fde0d8d1c378208c15020c631cef8230c379d39df850082b24176609a3094f8541412e60e8104a8834c4108e0d0705c382f1c1f2e0a57059b828a41eea0d9d0704836342452246f09094ed7e14020ac907ae82ecc663e2e2f0b7b8b61c108e0c4707238341c1e0e0e87048382e1c178e0867070b82e5c14ae0837057b8249c1ace0a17062b823dc152e216f1d4f839746dde099d06ce83f741ae60a29068a83444443e0f890724835c430ee08b5074087cac1ca93a9f856483d7417660f9d040e8307472de0d730514839e414aa1f5909948484c18920fdd07088807c1169331f85648b49c1492084904838221c1a0e0c8704238389c1dae082704bb8b07c16a20a3105148887e183a2faf06d44b07e15920bb30498834441452115f0de24807e3e920b149ff7c2b241766099d06ce8aabc1ae52bef85ae83dec15f60ccb05e5822ec1c363baf04ee4a7be1b660cb304598f7ec082633da9b77c2b2417660e5d04ce836741ae60a2906888bebc40dd24ef907782d741f9619590d0a483be16ba08cb07e58332c10560a7b07bd826ec11660cb30803824f42c31256f87b286d2272df0ac905d983e745a5d216f850082b2416a209511317828a41d020c1d17d7836a4158216e9072e491be10aa0ea29c37c3d74664e3a2f0746481be20520ac307064bebe15920c1d065487612775f0ad9055c4aebe1f2e085706838321c108e08870a6b496be1c8a08e5196385284146e0e3706438361c328209870fdd4aabe16e60a29071485b3a795f08bb055d8332c1b960fab04b585762615f0ac906ae8746c572d2f2f84bb8dcbe190e3fa69397c221c174e0a370def852845ace0fb89697c3074103a0a2906b982154265219c90fac4f8be1d921be49717c2cc41a62262f84a884ada745f040306ba4a8be14020f5d064c86c12785f0a4d051f4b0be08020cc906d983ecc1fca1881044a82f2414e20aed07948735c26f20a4105a182e627b9f311104a68cfda6b9f0401066482d747d1e0ca1070c8bd3c11620ab105808c22c65360dcf07bd8da046936372106658258c16b60e3b059682df414e92f4f9f278a22c6c6e380f07c783b3c141e0fdf0757828fc13be093f079f832fc5bce2d269f27ca22c5c9f0cc906d98d8dc4c6e21e707bd823ec19f6368109898e03c350a0ccb07658372c16560d5b051d82cec1d56095b04bd820c418620d631f6b83b241cd2118d041a82bcc28293e8f850082b24141e270f0758826c410520c290617838bc179e086d11738959c139e0e1914ab8321c1d8e0d489387c943c2626288b1b1b4cc3e166a14010c9283d242abe0a769287c3f7c6c1e0daf043688b9c4ace0e1919eb4d83e541e081f07c282dba541f0e1904ef832fc5cee093f079f8a7dc67ed380f85ae836cc1ef60cfb06658372c117609fb04bd8b29c12c533f794458d8dc19f60dcb04bd8358c4ace0a3e94fbcf15c5bce0c8707638a22c6c6e0cfb06e5825ec12c60823040f8f4dc1c6a0d35059a82d2c12961401073b82ddc1e0e0d8704738289c14020ac9046483d244dd21c2b1a2883a0417520ce904c08582a5cef0a0107ae82ecc4b6e22b706218290c1c860943068f83bbc52ce0c87044383d4437360847068383d9c14ae3481044282634186a0f21088983a024b6f0ac905d9835b416da0a1f062e83b5c17ae08ef068383a1c120e1cfa915bca22c6c6e0cfb06e5825ec1ac62d870a0089b044ace2b36979bcb4dc279e16db10eb8667a566f0c1f0b17850047a6f0f6518534b4de2db61e470b6f86222726f1f910c24876442f923e569f1bc31b4546e36378659898de08260e131f1c4a8de1ef60cfb1feb8332c1b96087107d88232c1d56118d0be4820c27faf0f7b081c8332c119617c89debc38641eca0f4899ebc32bc175e086f0637826bc1a5e3c5707b2821142afd21d7860e835727daf0cc905ae82f24690e0ee117a0834f4176922d785648257419d216229a6bc22ec13f638009c6bc29ac12d60b6b06658372c10560c1b053d8272c15760ffb0fd28258c1ac60b5d0f86852347b41295786eb825dc2802121a9f2bc332410621ba104c882f247b2e1da1085785ae278af09770a008db9a68af0cab0c248332c117610ae982bc25ac3b221b2908574be5e18e20f289bcbc100419021bd505d04ae5e3f42095c99cbc3c14146a0a849ecbc100419920abb04dd8372c1056096b07e582f243b420c809b4bc3d741766081f05b78277c147e0f3f065f83abc1f0a0ce504a68e49c624e1ddb107383074190e0d5d06cb826dc1f6e0ed704eb83acc1a0e0f070719829dc18ae0ddd06b9821d41b860e0c9d0bc28041eba0ec7075382e9c146e0fb71ac38ac841e920fdd04d98211418fa0bb9069083a941e712be78bf5825345bcd23e7885782afa7bcf1a1b05994b79e110e1cb906438209c12ee39070d184879e14d61f3b0665858ea6dcf082706eb825dc564e1a309973c3534698122e78e458358a79cf0db3041a851e42b1124e7876983f7271cf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ae1173396a0419e20e811a339e1841d660ec10704820e416120d1d04ce838a41c2a259d1a6382e4c1f720a5f05e483c54134e0d07041b83f7414fa09dd1db6830f4147a0dcb07758236c13b60b6905ba837d41da209e11fb384434159617d507925bb4608020cc90564822ec19760abb04dd8332c1d960dcb041582b6c1f760f2b057583fac1f3608db05fd83f2c16ea3f6723a883b441b020de1064082f241b820ba9051483854116a0f15062a82da41a3a2086a3a8c100419920b5d06d983f44690e0a9104e0839a418d22fc10640847d414be08410792837d41cfa0c3d046185dac1d057151877c95e4419560aab1a2b8332c1d9608bb04fd8281cf4a2096d11f35e946de2208f506d982dbc1e7e093f07ef8283c197e0abf07a589e1c7d4e2aed13768ef5c190e0a9f068b82b5c1bae6a011d70839cc5b26090b070482c241caa17baabc8d0244215e30571f2b822ec19760abb075d826ec19960ecb06e582f2c105609eb04cd8396c15b60f7b078d8346c11b60bfb074d83f2c18f20b6f244891a441e7e093f07ef8283c197e4c90a348c33241b6653112f7082dd4152a0e9505e4839cc1bc208c3077682fd299230a3f15fa91e8478ae0c87076382e9c27fe3bd6a448c3eb414da0e3f2e7082a7a81235f1104b682afabe234b113788c2afc1e96093f07ef832fc1e7e0a0f051f9a384157d4b11847a95844157d531182008214416460fd104188378413c2379705e083f04ec220ccb072d829ec1cc60cf504618868479ce0ddb04aa820ac11363506bb08dc78419915611856482ecc1e960fdf3108835b416da097f06bf8829ac4230ac905d995f841e7e0a0f13768abb4655a278706438ef5c11920d17056b8375c75c22d93070482c246b620a2904b99df861caa34c6abf0c2804121e33bf06db82edc1f6e0877063b8341c1e0e0c8707438361c120e0bc7066b8325c1bae0fa706e38eb841f721eff1deb5c78614d6091b058d82f2418f27580af70c100419920835297082e4410a2099105e482dd419020b2904208fc82a5c3040107e88580413c24dc0ae70c36cc1a26186f1ef35d3863d8237beaa70c321c89c164e1846e83c8a89c3084513975e386dec239330a505a386129a29570a0696584580e0c8707638229ccf016f619ef98e4cc4a8e3026abb0c331c1b8e0d0706c3820dc14ee0c7711e35cd861eca0e451c5358d861592090704438341c190e08470413834c4d6420b30a2b0c241c22a222d6acb0c2b241f6e0c770b3f8321c1b0e0dd706e384f7abcc308c33bd05b9863692263ea730c2134e8c25661a330896bc98c1466187c798c04785e0c87160383b1c114e0ba707db83d9488c26781055f531861c8a6460ba30c3d2ccf42288ab230cbb045115446194908798af0c30ac904138325c15ae0dd7108d828a2c0c30c4d28e099484271a4741209053e865e8e0878bbd0c33b4219157a1879a8ec9acf430b351b2351e86110e3d672f2056e86ba420f8b059a83cd428020f4b053b825dc16ee0d0706438361c198e09a704438289cf6420b85219083f7c159e0abf059f86b943ec608bf045c83b7c1e923df31374833c41b660e3f052f82a7c53de1a9b04a98f8ec1a260f7b047d833ec350a0ccb07658372c16de0beb05cd823ac1bd60d9b04ad8b0bc1ce60c95110a83c9417ca0d5908d18c5faf6430fdf075792c82d64308a90f6f52c862fd62d8707c754c8610b20c59127d50c861fbe0eaf0bf5574868c0208bf3a2083f7c1d5e4520b290d5a0416b94521bae082cfc454a0acf29e09c4861dbe0f8f3090d608457e94121820082d74e202083106c883e447b2e74210665829ec12c638010511837ec1ff609dd0765820ac634e0f2b05b59e082e8430401046582cac14d67821bf8083202b0432ea727e083f543f4a09fb07fd8332c10560cab05b58fd9a9f830db33cc086a1414d60b6b18238332c10560a7b07fd85f7aa7830ca107b28afd411ea1c1536e0c899c714d4dc185e08de5aeb836241226083284167e0f8f3360827541baa0acf376054706195609ab0665820ac1af67a80b760c3b7c2fd6798116f3828facd830acf076f9f3041eca42c10bf5847ec6b9e0abeb160cb79c2fd542c1ab0085faaf9830fd507b285fac110e2de7064393204850144c187b283b7c167e59413da0823d4de820a4b28a08e29cbe830a4506f75bd06701e71411c53829146c6e0deea3a0ce35c35097b41851f8b01c78ae0c8707638229c174e0fb7046491e0428ee47811c5382afc108a081f09898d8dab28310e338a091904147d7141847a94506382a2266b0a0c68c412ba5d01056457906159209070b11872e41a0e0ce91cf951906580e3c57064383b1c114e0ba707db99e02c4830e850d2483d9485024c01064394102e883084d31808321c110e0ec7045382e9c146e0fb72fc0541062fd626ed1c5350106132a0b1d05b457e061eca0fdf07579b604af0317eb33c0c23248f030a0107ae8d61c148a14a11d0b83acc1bba090305dc8330412b16d818bf587054714d7581859182a5417f165818be48ba9c57e9798186d98ba9c9d020ccb0655829ec7ece0d6305b58c11c11861de8a740c29ac13f65900ab40c3f2c668231a713df5ea0669ae0962ad40c36dc10ee0d070743820dc1f4e20fea140c325c1bae1a312a408257299030a453f0090402a9030ac905d98839c36e20d8b08755a206149a256710f387794c1031a851fb350206149631febf80c332417920ee10ed082f44189a0a50b380c3eac18d619c70665820ac1df60cb30e638611ac6030ac904138375c6c4d5d01987383674660d4d0182008332414420c81052088d9c17a1590186d98fd9c6e4e1de4b880c313410a21849041850406108a7600bf00c7e443b2218491fb383dbaec030a45073755806130e120d0faa518061d5e0fdf07b29e002d40308c307f289862e4032c4705ae548066e5e3366b100c272c32a2327ebe00c207c147e0c4511ff53006110e0c87107386dc418aa1eeabc00da0041c8a3266b400c35344b5d480184838221c130e) (ReplayFast.packedGroup 6 0x5f19a78c82e14ee314f19a90083e3aee330a4d05ef96084215e08bb055d826ec19960dcb0415832ac12d60fcb3040574661d5e0aaf07ef914641f1e56a939b051466170a0abf052599fa414320b6505ef82cfc081e0acf045f83b7c91d20a3f260c8207ca4323e370681887fc190e2bf5214054866109a630106439b0641a0621feb60cd3984b7414c19aff482134c6022c07064382e9c615e0bd7074398064acc25ba0b00cc340c10f27db105b757fa6726e3457182b8f95ccd9210aeb3f4c2f7c167e040f0567822fc1dbe50a9068182a0c215e0b6f20b882aec109a0dcb0fb1825ac350a727138a88207ad3d30cc905818220c215e08bb065d82aec13760ccb07658372c10560e5b056d8101c1fd60f1b068d8236c17f60fcb063c91a441aaa0f5516ff834cca5c2113906d182e4413e60eed05e4523a6170a0a4d050c976c2c1d30b3f2074d2ea4197e0eaf07ef995a4714e0d03055796da4109a4170adb4c2f7c081e08b907c782b3c157e0b85085782dbc1576727106e5825ac3509656985579c5a4159a496904a68c3ea92d354e13c305c5a614020ac907e48e86c67160d0304269bd84d7524da9045c91384c552278715768fa9cc95237630643823241e92208705338339c15ae0dd70454835c468a2088d0646825341a423397053c82f7c1f1e040f056782a7c6d2e0a5f05c283194a96263310d425aea616e26da8a5d4c32fcc7520d4d151758ea6fb520fdf3e005f6a611ea0fdf3b545b6a6aec208c8a6d4c2b241a2a0ca904648331c158e0ec706e38341c1e0e0c8706c3829dc116e0dd7063b8be2c591576a9b6e095aa61a060d4d20b851aa628022f2f2bd056aa61e4a63b105b452aa66b620e0904b9911c2c5530d9504b6992a490020eb30bf58374c698e2e86b254c36dc1a0e09070bf596a02d1530a01174382c24375550a985678103c1e7e0ecf075783f7c197e09df050783b7c1c325e2905c2964a4382a6d290fb194b241f5a0f6528388e29ada53084d2438832841eca38a70fb183eb4a59159298a00825dc190e08870fb194b241f5a17eb3a30578a61f1e79c907428261411aa0ed5040f82dbc16c20f653bd882a7c1f5a2d4931008344c5fb60f7b047d8332c1d9609fb06cd8281c1a9a162f0a0083d741b660bb30b178bdfc44fe337f0dcd828fc108e0c4705238587cd4020d0707838321c1ce60bc7047b82e9c12166e6106b98806c137a09150da78382af3930e4520e48500412ee0c8704438b49caf4141c987b287d8c9d920fad193353b26b7420a6d3e04945c2cd9338fb04dd51b26120e2c2107a4823248ac20f3531b054b261d9e040105ae836cc155e5ba13380893bc14da0e3f1a4d86a6c53de1a8507bd823ec19f60afb066583b2c1b960bcb051582cac17560ceb05f58246c16360c9b05cd82d6c1eb60fdb071d83cec11760bbb063d827ec1c0e0c2b0695836ac11d60deb06cd8296c1ab60edb051d82cec1b76087b050383aac12b60bdb04958386c18f24f7120c483204ff12744907d98214ca1e209dd070995fc2e8930cc906d9839cc0826504905e48105415da0ee117cb5412619920ec93ac497e22ff130c4d1b4057e2616ba0db336c48277414a65389063182bcc106a08950eeb8a8ec153d538985ae83df416fa1f5708eb9c5c2db130b5d046e863d2eb130b5d054a82e44106a12390eb183f9411ba094506ec8254cf2e141898200833241b660e013a84839cc08264089076483a4417e2192b052683134f0120bc107e09b224152a1600b644c2d74c9120a530c7a82772c9130b5d06d983cb423ae0fe5077982bcc3ece64e106315022619920b5d05e48105415da5e6104f982d0c13ba0bb50529831d4139a43090a889ea047dad4309820083134174615f9051082bf2ea130cc905ae836cc1f6608533604943c4b81209dd070995824149a680927049d02417914e09874882fc4808156098200836cc12c60d633d40902045c9e143b07858fb5c1b8218fabe04c21347b9d5c0984c88703ad8136f7102048de1ae8131dd7220482714153d440985f282a7af0130cc9076486652d0130b5d06d983ffc1b320b3d065e8318c11160835056282f9437c957f18200833241ffe0c812e78836d413b26af10eeb9c7c4149a75f107c0825047c5e7420baf8c2af4174659f13a1082654c2e159f1820082e04310e0a9eb8f8c100416ba0db304b18358cf5022e4f0a1d83c2c167a0a7505c0820d454820f2cb578c325422d60f250b26820d4118a0f451720573c616ba152106918703c18c609d105c883744167a0d3d099c831c4168150f185ae823743332294105268330adee30d1320d853dc608020b5d09c688dc4c0c272010aca83ae4d1024d012ab88380457de0c2133d88384c197a2f4105e8555c608020c810f4a9d082f2e30cc9041a83494082a1dd4b8b8c635c1e595171913f886fac2e30b1d0645505c61402428123d08321c1d8e0ea705d3828dc43fe3bd7046483ee49f4274e0b938c3be43ec66cb12958509c6b0e228e704bb571c616ba09dd07418e39c1175547187c79960490e1447185649df8414515871b5d885facf1c14871856783b7cc24150718bf58221c23f60c8704bb850048582288abbd8dcd84e8c25ba0b3d8c100419020fe1061082f42d763090704c38341c1b0e39a6b1d8c1004184211f4bed8d4c841eb95db1aad8842bc5d4e17c93cc0556c611760abb04dd8332c1b96082b0655825ac1f9617c91fb3506c619920db304a98b0bc1ce60c95110a82f9417920ff1202082c7464a60e911d7e54ac6147e081f3a588321c57ea3c56b658c23d4a9614cb1843697382e9631eef0500552c61402081f05b783cfc127e0fdf0507832fc43fe0c8704138325c15ae0dd704bb850048502090d3198928c419560ccb05f582e6c11766530b198c28041cd6096b07658372c1fd60f9b055d994c6215e0abf195688ff477ae3ae1173396a0419e20e811a339e1841d660ec1058482674698e0b9308fa8297c1e2a0f24a518c280419920b5d07ae9bb44215e0abf195688ff477ae))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xebb06658372c179609eb04cd83dec17f60e9b26585c7e61ffe0d3f07ef83cfc127e0ecf065f98be29df30fdf079f8277c127e0eaf020798be4170a0f8f048c90be4b74162f9b27c90be6167e0a8904b682afc149650a8ba7cc32fc127e64f984ef946e4ccf2084d2f3c83864fcf20b35079a83d2c28020abf053b825dc16ee0d0706438361c198e09a70443828dc144e6579285485fac11920f49058199e84e8c222290ec9595e6b2f254710fdd95e82b2f30d0330dc8297c9f421fbb07c7923a457e97e7987b29d9e2bcf30865070c959e4ecf31c1525ec559e61e9610e2b33cc2a241c326879051f8b79c78ae0c8705d3828dcf37217eb0499942a41eca6db92c3c83cd4280230ff300c561e6382a4518b43cc22e4f3720933285483d941a0610af045d82aec13760ccb06e5820ac1956096b07e59b6e4149a1a851fb383284d3d21c1524dc8207adb730f8f37ec82d841c8a46c908928cc3af3730f65055f83d2c987149b9a5ec8f59c43fd51b98525918e2c3737eb9063682afafd730401066482afc215e08bb055d83aec13760ccb06e582f2c10560fab07b58396c18760f7b04b582fec10760fcb09d496ce413e20df10778832041e9a0bc905d88f2bc10826f39086c820d2de730db304aa83254144a12070739823cc16655b398200833241b12098905c08320417826d39044a85522da731e550664836cc215e08bb065d82aec19960ecb06e583eac1cb60f7b07cd825ac17f608350c4082f941ce61f2f05e4518e61f16623904ff82ffc1c320f652fa093262c4730f3f065f82394382a0e1931ec530e6141e0e19216096584b07257d90a50560e6281a403906438375c12ee10d50d18500e61d8e08a7051b99e02dfb30ecf07c78391497b157d9841b828dc1a0e0c87076b8209cc2814bd9a64c824cc117e63d9855782f7cd3b2098505c299764ebb30f8f07579a002cbb30adf07f782e3c16c260e8b4ecc3b7c1fbe0eaf236c8213485020c87044383b1c114e0ba7051b83edcaf0146d9b4008103c159e0b3f07c7909c41c7e0acd020082b2416ba08b918e38321c104e0d17064b82b5c1bae0977214093664194217eb05309c484120e0b0724008340c1a0e0f07052f94664198e0db707a383adc1df20eb304d982e4c17c60a9f06328af9c147e7861048683f241c522f8b0644822d458fe0f15062a836c4410e0e33068e829f4b8e20f43071e83ad4bf320a6b0735825ac1ad60ccb07658372c17960cab04cd82b6c1fd60f9b04e58336c1f8a0b75066a837d4106209e131d88aefc19015f998d428dbec1fe27d990665832ac7ece0c31041882b2c13c20e910765844341f360f24beccc33ac17d60b9b2d5453666140223fd195683d24119268a938cc8fc9c95520bb2b8ccc3be481d1519985d985fac14c2090705838261c90020d0707838361c134e0db70553838dc1d6609b31b7f822d41d160e5506b982fcc76314c99ae8c832841d5e0edf055f82abc117e0b3f07ef82b3c081e5f19051f8afd4c581) (ReplayFast.packedGroup 2 0xd8f05c292012ac0b0f5d390282f7416c60eff06a782e14e9f17205915292012a40b0ad1048c8283c1c8a0fdf04ef83d94197e440523549d762880b0cbf07c7824648d524c98a402c24fc155e08bf020782cfc159e5ff987ef9cfe417be64f916a4825b4157e23e7052587d8c97f35df9054f5cfe617be0a0f05578103c159e71f8aefcc22ec1576)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfad07578283c1d9e093f079f822fc62220bdf0207825b4167e0abf16a4832fcbff20a4b277c83b5497f210aeac82c103c1e7e093f075783b3c62225205050795814187e) (ReplayFast.packedGroup 0 0xaaf056783b7cb20a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 100 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 100 ||| neg 103)) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 72, 85, 90, 113, 153, 169, 180, 193, 200, 207] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h72, h85, h90, h113, h153, h169, h180, h193, h200, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b32 b36 b42 b45 b56 b76 b84 b90 b96 b100 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
