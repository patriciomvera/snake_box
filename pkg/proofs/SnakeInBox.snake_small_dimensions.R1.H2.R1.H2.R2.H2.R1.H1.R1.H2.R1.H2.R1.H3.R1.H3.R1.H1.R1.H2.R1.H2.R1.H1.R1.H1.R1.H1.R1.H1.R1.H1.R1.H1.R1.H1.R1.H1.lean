import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(22,true,true),(31,true,true),(31,false,true),(7,false,true),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(22,true,true),(31,true,true),(31,false,true),(7,false,true),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603750407))) (.fork (leaf 43433863536647) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 97316511015049) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 97316510998665) (.fork (leaf 114908697043081) (leaf 114910844559497))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 59926403964941) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702859460757)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 48933703852103)))) (.fork (.fork (leaf 48933703852101) (.fork (leaf 48933703852041) (leaf 57729796874249))) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59929625501773))) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793849485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 52232238784527) (.fork (leaf 61028197556295) (leaf 61029271330887))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364644900102929432590) (leaf 122609573945487))))) (.fork (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 123709085573325))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327672078421) (.fork (leaf 64327403610181) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 134705007206611))) (.fork (leaf 134705007206597) (.fork (leaf 134705007206549) (leaf 134704470204565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 123710025212121) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300565) (leaf 68727329300533))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980598971) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4309255))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4292893)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227361))) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4292925))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292959))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4456879) (leaf 4555183))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4424137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 10201292824))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97) (leaf 738238467)) (.fork (leaf 2348851203) (.fork (leaf 4496580611) (leaf 37934023614467)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 109412615250051) (leaf 22541666230281))) (.fork (leaf 24740957921293) (.fork (leaf 95118293049477) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 82209907429036952849072140) (leaf 46732801187861))) (.fork (leaf 117110136348821) (.fork (leaf 84023517438318590189256710) (leaf 18143619751945)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (.fork (leaf 52229017165851) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 35736342700049) (leaf 55528894341157)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 1368103) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 130303739076749) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 131404458745999) (leaf 129968307114532419996565646))) (.fork (leaf 62126769446957) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 1499191) (leaf 65424633159703))) (.fork (leaf 135802505322663) (.fork (leaf 132386453901670706190794902) (leaf 66524816023607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362477601) (leaf 54431396159491))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933166948361) (leaf 99135754527523827993837576))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 51132458688581) (leaf 51132727140421)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 114912858267791) (.fork (leaf 131405666967695) (leaf 122609439695047)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (.fork (leaf 131406606491847) (leaf 62127843385361))) (.fork (leaf 51133264076869) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 135804250415303) (leaf 135804653068439))) (.fork (leaf 66526426865737) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))))) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311441666201))) (.fork (leaf 119311307448473) (.fork (leaf 138003407790235) (leaf 68725718556701)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601379020) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 141302345490653) (leaf 141302345474265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 7718346851) (leaf 6778806307))) (.fork (leaf 6913024035) (.fork (leaf 16309379299) (leaf 16309313699)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 131407143526599) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 66528037642313) (leaf 147498100659037338362216616))) (.fork (leaf 147498100659037338227769512) (.fork (leaf 139104127393965) (leaf 68727597867061)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 66528440393785))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 17114816755))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 4243725) (leaf 4309265))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4325659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4260161) (.fork (leaf 4243781) (leaf 4260185)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4473223) (.fork (leaf 4424085) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4424121))) (.fork (leaf 4440523) (.fork (leaf 4506059) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4489709) (leaf 4424181))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136350985551916) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))) (.fork (leaf 136352864600136) (.fork (leaf 136353669906516) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe0ff683fb40fd837da0bed80fb077b41bda05ec19edc13d803da1eed07760376c35d815da02ed0e760676f02760c76823b401d83eda0f6d81db06db416da036c1d6dc1ad80ada196d04b600b6c3cd81cda066d0d360536f809b071b418da046c186d0436c00d83f5a0fad03d60dd6e0bac03ad0ed6836b016b619ac09ad00d687ab03ab781ab06ab4155a02ac1cad0656c0958315a08ad00560f96e0f2c072d0d9682cb00cb61d2c0d2d0296864b024b7e012c1e2d0716818b068b4145b01160e16830b40858305b820b000b43f9a0fcc07cd86f302f34079a1dcc0dcde05cc19cd04e6807307b341d9b03660d6682b340598399b833301334319a08cc00cd87d303d340e9a1b4c0b4df01a60ea6835340a98329a094d8053079341c9a064c1a4dc1498049a1c4d06260226c3098109a004d0fc607c6f03c60dc682e3407183b1a0d8d816306634131a018c1e8dc1d180d1a1a8d05460146c3918191a048d0c460446fe008c1f0d078681c306c34161b01860e86834340a18321b8243004343c1a0e0c060d868302834041a1c0c0c0de040c080d000687fd03fd40feb0dfa05fa80fd43be81beb817d067d413ea01f41ef583bd01bd435ea0af402f5f0e7a067a813d431e811ea00f587dd03dd40eea1b740b75c06e83aea0d7502ba0cbac12e802ea1e75073a033af0d3a053a809d438e818ea0475861d021d400ea1fb40fb5c0f68376a0bb501da0edac1b680b6a19b504da00dafc3d681d6a06b50d5a055a80ad61cb40cb5025a862d022d7005a0f9a83cd40e68366b059a019a874d41a680a6bc3268126a01350f1a071a818d61a340a35011a870d030d7021a0c1a820d400683fab07ea03ea86f5417a807abe1dd40dd502ea86750275403ab0f6a076a81b5435a815ab80b50735419aa04d418d58235003543eaa0f540755e1b540b5501aa8755035560554195504aa805507957072a032a8695414a804ab0e2a062a8115430a810abfc00a83f2a0f9503ca0dca82e5603941d9506ca81650665704ca00ca87a541d280d2b0d4a054a80a543928192bc0928312a0895004a0f8a83c5607141b15058a80c507457068a028a864541228022b0f0a070a818543428142be02141c15060a810502054002b0ff207f281f9437c817cb80f9077941bca05e419e58279007943dca0ee406e5e1ae40ae5017287390339409cb0c720472803943ec81ecb81d906d9416ca03641d6583590159432ca09640165f8799039940cca1a640a650132c38c818ca04650c320432e00641fa507d281e906e960ba403a50ed2836901697866902694034a1ea40ea50352c3548154a02a50e520652e04a418a50452802907c960f2407250d9282c900c97c3a481a4a05250c920492804961e240e25031286890289701120e12830940848304b0412001287f141f880f8bc3788178a03c50ee206e2c0b88338a09c500e20f62e0ec406c50d6282b100b161cc40cc50262863102317f00620fa283d140e88368a0b4580d1075141a8a05441945c1288028a1e4507220322c3488148a02450e220622f02220c228211400883f0a0f8581e106e14170a03841d85c1b080b0a198504c200c2c3d081d0a06850d420542f80a107214190a048418850442c01083e0a0f0503820d82e0b0403050e82834101416190409050082878103817818106814140a02041c050602c0808100a00050ffc07fce07f81bf905fc80fe077e60df805f90cfc827e007e7e1ef80ef9037c86be02be405f30e7c067c813e431f011f3803e07de41ef207781b7982de00de43af20d780579e1978097900bc879e039e40cf30d3c053c809e438f018f3811e061e410f200781fb983ee01ee437720bb803b9f0edc06dc816e43370137201b987ae03ae40d721ab80ab9c057039720cb9025c0c5cc117001721f39079c039cf0d9c059c80ce43a701a73029c0c9c824e402703c73838e018e434720a380239870e030e4087218380839ff001c0fec83f640fb037b20bd980f6077641bb205d819d9c13b003b21ed9076c036cc35b015b202d90e6c066cf026c0c6c8236401b03eb20f5981d606d6416b203581d59c1ab00ab2195904ac00acc3cb01cb206590d2c052cf80960716418b204581859042cc00b03f320f9903cc0dcce0b9803990ecc8366016661998099900cc87a603a6781a606a64153202981c99064cc093031320899004c0f8ce0f1807190d8c82c600c661d180d19028c864602467e01181e19070c8186068641433010c0e0c8306408301033800607fa41fd207e81be982fa00fa43bd20de805e9e19e809e900f487ba03ba40dd30d74057480ba439d019d3813a063a411d200e81f6983da01da436d20b680369f0eb406b4815a432d012d20169879a039a40cd21a680a69c04d038d20c6902340c34c10d000d21fa907d403d4f0dd405d480ea43b501b5302d40cd4826a403503d5383aa01aa435520aa802a9872a032a4095218a808a9fc01503e520f2903940d9482ca603281d290694814a064a704940094878a41c500c530d140514808a438501853c08503052082900140fe483f2607c81bc905e480f20772706e402e486724139003930f64076481b2435901593e02c81cc90664813206324119300640fa483d240e90369382d200d243a920d48054986520252402921e480e49e06481a490524809207124189302240c248212400903f1383e201e2437120b8803898762036240b1219880989f806207a241d1206881a890544c051039120c8902440c44e088800890f8483c201c261b080b090184874203427814206424121201081e090704c0c1034120a0901040e04e0c0804090404800207fc60ff007f10df882fc00fc7c3be01be205f10cf804f8807c61ef00ef1037886bc02bc701780e78833c409e031e30478007887dc41ee00ee3c36e016e203710eb806b8c0ae032e2097100b80f38e0e7006710d38829c009c61c700c710238861c021c7f801c07ec41f6207b01bb105d8c07603b620db102d80cd8e09b001b10f5883ac01ac61ab00ab10158872c032c7812c062c4116200b01f310798c0e6036620b3101980e98e0d3005310c98824c004c61e300e310318868c028c7c046038620c3102180c18820c600301fd107e881f406f4705e801e8877441ba00ba30ce804e8807443da01da3c0da035a20ad101680e688334604d018d10468803407d4707a803a886d4416a006a30ea806a88154432a012a3f00a80f28839440ca034a20a5180940714418a204501851c10a000a21f9107c803c8c3720172203910ec806c8f02c80cc88264403203d220e9181a406a44152202901c91c19200922189104480048c3e201e2207110d880588f80c4074441a22051019110488c02203c220e1103080d08e0a1002110e08830401046081000110ff083f801f8786f802f8407c21de00de181780678413c201e01ee1c1dc00dc21ae105700170c39c019c204e10c700470fe00e01f6107b081d806d8416c301b00eb0835840ac032c38258005843cc20e60066186980298404c21c600c61e046018610430801807e841f4303d00dd082e8407403b43836801684334209a001a187a803a840d421aa00aa1f01500e50832840940314208a1802807c841e4207201b21c164006421d2106900290c3240124201210f100710f03100d1082884044038420c2181080208400421fc00fc1c0f8037820bc101e00ee0c1b800b8219c104e000e0fc3d801d8206c10d60056080b061cc00cc1026086300230700600fa083d040e80368305a001a0875041a800a83c3280128201410f200720819061a400a41012087100310702200c208210400803f0307c003c086e0417000703e1d800d8102c086600260403030f40074081a043500150380a0072041902048018818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163a94e4c59d43c1931c985768da243f4e27811ba04db263ffe1e7f0f56832fa55931fff0656822b42d7d3cc98fff85f5c3d5a09369264c7a2c591138c9869687c8c61930c0d1064cbc443bc53f498696830345b021e1b1da4c362c15352b4984fc857e414c60ad09ea4c5b2c12763e710ae94952618660c6312108b6841565214985358356c48421df89b24c7a2c5f1126498f458576a7493093b069d87a2c1496082b0fe58fe2268930ac9061985694174a15f89824cd6c450e23f8991d882d225f130aab069c4de2618023f61043d87eec12820a510b5887bec3bf61dbb053d87c5c19ce376090c4c5f2c109609ab059c4da267ec20aed043d8319a551309d104a04ca263d160aaa9144c356c79131e8b0ae54b22615560b389a44c580c16712489840085a842b4209f89844c2a842bf120898bf28318c2dc615db0bed87a2c1096082b0ff588ec417292d098619832ac2e760ab304b28599416b1210984d4858a27c1316090b144b82610f61fba9b04ca8242d9126098b7c834e274132c01066a4a826120e168705548f026127a1dd10ef44d0263e2a17e911d8830ac1b1608cb0b3582b444a0137f18bb482b424fe30c330b4582e2c3d16178b049d8c3c43e7626b092f8c7a2c2d1539f184de8cbc4130609d3049d834ec3d160a4b041587f2c79e132f19ad88a1c479e323b106a44b3c61566165305f9493c63ed20b949c78c2a0451e30a090b144c3c6137a15db049d85b8c130609d293b8c7a2c16753b718bb4877e256e30c330b4582e2c3d16178b0aed824ec3e7616e304e985bcc15653e718b8987c4c19e136718401879f24ce31e5105544e9c62fca0c630b71877e42bb62c718f45829aa68e30a6304968578a70e315b90b9c4a1c6186615cb05e587f2c3d16178b052582cec17b60d3b1b5848ec6159208190bf4858a26b630c330415858ac3d160a4b0aed824ec197636b18b7189ac613a615d30b29831cc156522b18400823843dc20a809a58c5b8c49630c6305594e2c61a260ab29458c2b24137a15cb049d835242ba608190b89858a43cfa0a2b1e98c5e2c2eb52d318ade8a6842cc62dd09c98c2b245b821629040c835242b960bcb1318c7a2c2f160d5b059d82f6c41413c318ade87dd41ac20b4305164e0c62b7a0c830b41833ca406309630516827b42c1537d1840082e2c3d562bd19a9082a0267a30d5b0f3e48f463cfa3dd18f458356a5ba317430b054d74673a20aaa92e8c7a2c127539d18f4585baa53a30a3305b18e68243a3178b1f68c7aac1a712ed18efd8ff8414f61edd1568c339c3d7932d186008d54413ba3f610f5e821ec3ece0ce70fdd8281c2f760a7b0643877ec3cd20af104a085f843e622d518630823226aa30c010b648e9442fc20c1104a087eec7522087b058382aa274a316c917c888d042d7a08c90bb38339c3b760a7b0483877ec40a30aa9067487cc25f2316c905198a644155209070f83876ec3cf617670b4b896463d7a1edd1b084a6462d9209e90b7487cc4119215fb1348c21ec140d3a918519856ec3f761dbb043d85d9c192e28e11fb04e2462b7a164305218582a412317a105584fc46101a2f1185ed85e2c123527119620879f276230b390ef18cc463d56178b05ed4f4462ece2d1193c082aa26a230aa9048387c1c3b761e7b0bb385a5c2d7a36118f1e87eca4c2316c9051982c1c3f8e08e7064b8fd84155216bd0af4834f419aa2011847987eca7fc316c9051987bec3bf61dbb053d8241c3e2e0ce7055487ecc1a7a16bc9cf0c20341a720b1b0525856aa7dc31e150fd94bb864ec2087b1fb049b8614161fb29d70c5b2414660d3d0af487ecc19aa1f170edd82f1a71c3087b04734a3862d7a1edd1070c34f43f653f6184738325c6ec32c010f5e49d862b7a09e7068b82ff446c317d30b21820ca5ac30c010ade87af42ece1f670473876ec2f76087b0b738219c1a2e08330be98590c17fa15d50bea87db248c308010ad082684118930618af6881862ece1dbb05334be86186a178c9bd0c30cc448234210ef14ae864a420aa699d0c2cec3d160aab049c4b6862eb6178b0f9d496863b7617669cd0c2dcc2b4529a18f1e8598c145921a18429829da7d4309bd061985a2c794230209d50c26f41866082b16e08f2863d161fc304118bc02494315bd06818220c106530a18bf2857e24143224110904fc86137a1e7d043a8d10416b53b218f84824543bd1332184008d00415913d21841a87fd25a4317bb0b234d48615b20d389290c5eec3ecd39218bdd8231a52431dbb1890c56ec1281212184de830cc5442082312108a90415652a2184de830cc3dc615e30fe18d0861a160ab29210c26f41866082316604c086137a0c330b4582e2c18961e8b0bc58292c2bb61f3b046d8eb025b8309bd0619820ac1456162b0f4585e2c149615db0bad832ec7583224105598342c548215e31660c7e8c3cf934c1856487ffc3cbe1e7f0b144c306127a0aa89060c30f42d793f41849e82774155137418b64824642e320aa895a0c2b2442820c3291a0c201c140e1dbb043d87c5c11ce2941960085af26283179305fe485062e661f330b144b90615920c330fe4820a415652a41868585c8c3bc5224184858318c2bc52c418f918778a68830d8b050d491062be209409c20c33742e5a1ebc9820c31b419821f909fc0c362c3bb52f818b9c857e26f030cd1054049e063b7609069dc0c79f415023381846d8292c18953d81861a8b6063e460d8c9ac0c21a43d7925818f9187b8a7303094114c0c322411913181864b8b00455013e81860087eec140e0941044482322550315fb05838239c790316b1055885b242d7a1ebd04f4829a415512081860a82aa27e031dbb0add4bc062bb61ee29b80c59942c4a0b949d80c30043f760a070464833241112350184f8825024a030a0504fc4e4062fca0c6305fc4c406154609650b3c4f806160e0ab11b00c7744155126018b6882502740308a30b3c4a8063f3a165f05bf833fc5803300105194d0061502162905c585e2c145530018f858322c3f65) (ReplayFast.packedGroup 6 0xb931eaac7c5c3f652d558600828cc4aca3765110a8b85415a625951fb087af410f617670fdd89d843b76094105c987c5c4f2a1fb29c2ac2a3c2de20cc9130a8fe5672420c0697cac2e742b3a1f8e93cac2fc410a21e69064385eec3ece1e3d055e4d6563b760a2692cac5b24146609dd0534857742dba08690f8e88a5410f62a95864b8cc543f6522958600856f43f760d7b04e38789c1a2e276104a087f4c128615c30be287ad4108a0920998ac239c7b512315846987eca7a2b0c331cf485b8c2db215db0f458c45614d60b3b1c8082aca5c2b15bd110a82ff24c2b0c010ade876643f321644910ac30042b7a1f931af2876ec2b762d9904a082fc42eb20d45046382b1c2f760a7b048b82dec10662de58b81824826bcb16c90ade87d1c2ece1e170f5e820cc10d21f0306a249b96180216c90ade8766417321f990b6985f142d8e09c70edd821ec3e8e3f610434859126ecb0a330b738279c3b76087b0bb38325c7ec235659c5285af24acb0c010ade828cc3ffe0ad50aea8775417aa1dfd0aeb833dc179e159f05cf87f7c147e093f069f87cfc117e0b810bbe82bf47272178f054589314180a0905043782c94564a09df0ace87834124e0d270593876ec2f76087b048387c5c15f615fb04738fd842d7a28a51c52c57746c2128a58b64828cc155209e9069e87cc43f661edd05a84ac962d920cf50ef08270c7d8a31c5121282074183a2fd90eef8214c5ac216d30b6e85f4c15521e170f44858f43b760a670ff649096100216c91e628777c10a6169d16b08bf642dba0aa904b4834b42d463a6918648fa84726209a1051a82a02638b0c3304858d0827d8b0b3b0f9d87a2c2f160aab1be882964167122c58f45826ea798b0d2d0b51820d4619124c59b5c8277c2c0a3a4504e182c9476892f458edd85a9c3f992745975487eca768b0c331a428242c1a161d95055982cec3e760cbb0f4585e2c149615cb05c5858ac456238449d22c2074183a31810eef821ec10a616d3068b85f4a708b0801056482d241a920c710f8e8c6044572087b06638345c6d0a17951f4282e4c10a62da90eef85aa41ae238f09f42c5f4c2b8a09449b42c33543eca08e51ff082ac43ba23c858b648d4441465348591dc8c9e42ea22705040a8dc1440321f1d115c4dc163e3a3f389382c5b241466300505548241c1a0e1f070edd85eec3cf60bc70bb387a9c182e16971102823943f661e3d0f8e85af2440b0b63066a828541ac60c3d0be64e016109617ca9402c7994411130058564830cc2d521f651c7c85ac42ca2086f0b51834b43bc63aa11f508576c17b617db11d8858a445621e8b0bc58212c17ca0b3b0f5587fac172a09650559888a474e138f9851987bec13f61dfb0edd85eec14f61f1704cb8209c19ce0cd5050a87ecc2bba0b930f5e833cc103a169d05918777c1a5a08351f5088ac4619132798b6482d8c15621efb0efd876ec14f609070b538205c104e0aa90fb283354102a0a1506b1820b2477316c9060a8774415621efb0edd85a1c2d4e1f17122c85ba43f9936b98ace8eae24d731e5104a64eae663021e0d195cc21ec164d22b985e38209c184e1dbb053d879ec120e1dfb05738f2027e730a33048387c1c3b761e7b05e385d9c2d2e0cd50b5e823944a730a3d0fd94e4e651b21f5514ec85b24173a2fd9196c82d8c100e0a070b038781c46821dbb043d829ec3cf61f171fb085f9c2e2e39d897ecc2d8c120e1f070edd879ec2ece1de70f0b85a5c2d7a1ebd1cecc2f0c4ab129d98b64876743c1a09270b93876ec14f609070b038cb66199208c90b788c06259b316a30ef14d3664b2216bc926cc5a8c17b61de2946ccae6415123e58906cc338413c2202897acccd6419aa2da90ee282e4c2fa53359851982394148a1fb3046985f4a4ab30a33041987f4c2ee621598ff987eca7cb334590edd8201c113a08c89d2cc7a2c2f160b3b05ed82acc15461de29a2cc8a642d912459851982ac43bd21dfb069e829ec3f66082704728335277330bdd055e4ae662de2089d11ccc33244d22318096ccc30042d9215bb04838a666128208510554486662b761dbb0fa34ba6618020bbb046382504184208210b2248a66120e20811b044b26610721f7506b049266180216c90b5887bec13f61dfb0edd85eec14f615bb048385a1c3e2e0c8704138339c12822c01170c82aa4182a17091e044b8662d920a3305788b0642cd215dd066a8f066142a1fb2960cc28cc3cd20abd0b728d842503315dd0fd94c0662e120aa8900cc5b242ba20815055487d9419a93be984818336c15b61e8b06c582cec3bb634b092f4c318c2dc539e99c54826f253d30a1905ca4c7a615920c190ff4858a25dd308070edd85b1a4dd316c90add87eec3b76087b0f7d8f80259d3234104644d3a64ed208009274c2004137a0c3305358356c3cfa2421051189da661121df89db4c26f418661fc3041185b8a7ad31fad069a4b5a61ab20b389ab4c5e2c3d5525698b6487eec6f92087b049e82c1c7ec236698b6e82aa24cd30cd904624e9a67e221de29534c572c16913269854e832d43c193c69860087f0468d309410add876ec3ef609109834c29ec19cd20698493878327f5309dd17684bea614a209409bd4c20043d420ca112804aea611ba084c99d4c5af42c7a0aa89ed4c78f42d792da98b64828cc182a0a15055487ecc43531f070f3d85a5a5d531dbb0f8b4daa618661dab059d85ce465530aa3055948aa617b6178b1be84b2a62cf216e31254cfe0410d538a992a4879f42dc6264906ad4fca61592082b05358356c2c52242105f28edc246530ca305594f4a643120b489694c7d1c118e1dbb0bdd8241c3e2e17c71ba08e8225c5324b10afc4d8a62d4616e29314c33cc3f653a298b4d821325453162905f282e5244530ab9059c4f0a6186609730b32821b419e13829930482e5250530b35066e8c722405308011f5082a025f931f2d0f6f4df262b761fbb0edd821ec2ece0c9714a04f7262e72250096e4c7e44109935c993b882aca4b931eab059c4e7261b16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1da505d28335c1aee1ecf04cf8357c11be0a1f048282ebc3c4a0cd90b518bc3479ea158f060e85e7c6e861f431bda8ac0c16b61fd306c58294c3dd60cc49ba1cdf441a72178b0555831ac3cd61e8b043c8d1241ab639438b2c8908252872c831f214c50e15522143851e8a0627c872843162187894788622431a218a334136d224394668353a788724fd10f64b10e519a098e9a21cbe7413ca0cd918214a10e519a0b8e9821c7ffc670609c30b618330c123a3f9d0f458216a670708010fff834e4155609ab0ad587a2c10960a4b0b45825ac2dd60a5b058d82a041a0a091d1230834b47a412c8385c48cff269070c330b4582e2c3d16178b05f58576c14561f3b11d88c71456e92b038b648785c162e1dbb053d8241c2dce172705548b85442071e7504864f80e10020a810b458262c17161f8b0f458362c2f16084b05f587bac14561f3b0bb588ec4638a0d0505ca823143cca160919904cff610020ac905928da742d860cc3127e8d5f411020c810ad8876c42c1e0b0f0f3b8ded416b60d8b066c827943dd608c4927ec2004159217010f8085c443e220b37065b87d5c6f6a0b5b06c58336413ca166b04fc4d5f6100226bd064f85a7c159e171f0f0f8ded4120a0d5b05ad85d6c11b61daf0f458362c2f160a4b0f1582aac17d6166b051587cec189623b118e282a0415b2163914de82e5412ca0ab912a48d3a2537b0ac9058a82f942c521e710bc882ea24d7b2f9d1d5ec2004137a0c33066c827947fba16d50f6a8275417be0b3f0680824143f5e16a3151e87a2c3e960a6b04b585bac3d360a3b068282314198a160904a987bcc18c6390105688e8f63c5a0acc951ec2aac17d60c9b0b1c821341b1a0bb90b5c878b419c6203d9a0482e527fbb08010564826f418661fff15ae87f8c102617330499833142dd61eeb04f5857ac3d160d8b0bc58212c2b96098b061582cac3cd6095b04a582a0447621e090524879c42c5208d1047482fe43b420ccd041e4ad76137a0c33192e8ded448420a230699857e42cd61e6b06c585e2c1ad609eb0f1d8e9761a0a095306624c97610020b5b0fad8236c1b16084b052587bac2ed60c4b1cd64fe767aea080097cec2004159209bd0b4c87a64133215990480858e415561e8b04f287d2c14d616eb04fc894745691369d840082b24137a21ed1c8e8a8742d321e9904cc856642c5e0acf059c824141556174f1a1a87a2c13ca17910415829ac2dd609f90b14894762ed208c49c8ec2004159215b10ed8879dc19b209e5069c8d74411892a1d84de8b3b417be163f059f821f43c3e09050fd78336413ca16a3069c82aac3d561e8b0bc5825ac2dd60a3b059d82f6c1a0a0cc518e2897a412a521ed840082b242e221f110fab8336413ca0d3912808b1c415552ced84de830cc120a3b6d0ff18204c2d3e0cd904f2834e46ba20cc49db6c8db47ada27ad064f48db64f5a171e9eb6c2b24186627ad0ed78df447d8a16a30bc58c714145617eb0f8d82f6c3d7616e311d88318c14c60ab30586825941ae60b950bd682f94745217910b1449eb610020cd904f28ceb61a720aab0f4585a2c12d616eb1cd6c2a041a0a1e090462486b618662f0d06178217c2bee0a7f05df8577c106e087f058f8f3d43c4a09050427829bc19b209e50b518d8b4725a3ec51be88c7142f160a2b0bf582f6c47622b749c96c7ffc138637b506ad87a2c10b6161c9b16c2004405a37b506ad85d6c11b61e8b0bc58292c2b960a2b06258c0b647622dcc9016c200477ea37d1069c85e2c15560a2b0f4588ec42d162dcd86a487824150125cd8b6487fc410a616dd06a282aa42eb20b07043d89d82759b24cd17868f3d4109e16dd056e8f212699b2d11040349336619a158f1466cbc3479e930cd84008bc3479ea1e4f05c78353c3f2e0c8f04db8263c409a1e2506618ded416b61f5b046d8336413ca0d8b04258292c2cd61eeb0b1d85dac18960d05054083314118a095306508e402409b0c3317868f3d43c9e0c4f05c78353c3f2e09b704c7824143c4a168f066c8fb146fa216a3069c8c7142f160aab0b5582f6c3d160d8b0b718356c15b60c63121082acc2cb208930f1a8240a5e1b16c9051989c36100e23410edd8241c3e2e38a505544b4363db20d389a86c5b247ec21ebd043d85d9c3ece0b470edd85eec3e0a090706438ba6415520bf10f344b0362d92277505548241c3e0e1dbb0f3d85d9c3c2e169716fa49fd63e3a1ebc9dfac572c7ba23e7499fac7a2c3ce22a689efac568415012df58f8e897d26beb380504d5497d6146616bd051e87ecc17263ef58b6985f4a5deb15bd0ace87af42d7a2559197ac570c3b860bfc9e7ac2e7413e20cc89a7ac30042b7a0a330ecc82e643f321e450be282e4c462927758f8e888d276eb1dbb04434add6172a16e304b2892c27aeb168b127482a026aeb082b051587a2c2f160aab05c58c9d27ceb15cb0be587a2c1096168b153ac26ac64eb0d39113ac2004137a16d91a90879f45ad20a80943ac2b4c17f930758f3e890843bb20bf897dac228c3cf937b584de8330c61a93bb58400826f43ec216e10540880a418960cc30b618a6d6149608db0f3e486d6670229349f5ac292c11b52eb5935a8dad63bc209b6935ac270c55693ab58ef08563a556b1de1062787e5c41b13cb586198356c2eb61e8b0bc58576c3e76224119548de825e6b0a5905404dcd619aa0bc70413876ec14f62d990efd85ac25a6b15e306c18fc824a6b0c031c9ac360c3cf9293584de82b0c11861e7c9f1ac7d442c512e35866582b2c3d160a4b059d87f6c41a9223586568e352786b1e8b04154b0d611ce3cd49a1ac2004137a169904cc8323c2e9e0b250b51878e418f216ab06c5821aa67ab1dbb0bb38f3527bab15bd05198234c15a61fb305fe8325c43ab087b04f34fb56146615bb0fdd876ec10f61e97064b898a245ab15ad0af64f356187a0cbc966ac30f42bd934d584e385b4c2f8938d593728b55251ab2ea904934c3562d861e7c906acc7143bc53f5585198fd843d7a087b0bb389d843b76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90504f2833642b3a1faf118d8d4341aba16a3145d85bac3dd609eb0f458362c2f160beb064d830ac2e761e6b042688ec4638a0b9504b2826e45c5128bb976d8c71441b6363b0415830ac14561e8b06c585e2c193608cb0b3582dac1b1a0d050fb1878b4118a0bf90b0482b426c770c3311d88896c18c627db0f4587d2c14d6096b0f4d8bc8c72020d050b048331415a21ef31d1e49f6e15920beb064d82e54109a1e6504dc858a42bf216090b35823141b160d6b06824bb6e15920b3b0f9d832ec3d16178b05258326c16d6162b0426834142f2230db9f048231241b731c51cad820ac3d160aab05f58326c3c720d8d0426878b4177216b9101e4e56e159223b1112d8318c411216e30f328576c2c521e8b0b048bc8a44b70c33055982594172a0beb0f45825ac14763a5c902dc20041502168b04c582e2c3f160c4b0f458362c2f16084b052582aac10360c9b05cd820ec1196166b0f7582eac2ed608db1f8d8826c2b3a1ebf065f8241418de289b84f2833647c05209b998d88c6a7e370ac9061985694174a0bc9066c8ad2266370d05110d48c6e180216c904a0856ec3f760c7b0edd821ec14f60d870fa382c1c2e8e0aa90f82824146915221b9a868357440352c1b8564830cc15661629055185e4414f1201b8564826f4186609e5066c823142c12178904248e24c144617391bda8f80c3c720c5d052e858cc2cb21eb90b5c8264c14da0d35042648bae100209bd053e832dc161e169f05408279419b2098b12d98ddae1b161eea93b5c30044f56366b12b58d5ac58d60d4e96b5c33841501356b9d358c9aa4ad70c010b64828cc191e0b9d1b9988a2c1281366b86008b1ac3f2d3a6b86008b1ac136d326b86008e1ac2b1e2c6b85ce8dccc7b9609409c35c81ac3c3e1e251155481ae5f561e251a554beae131e23cb1a5949eae180216c90ade828cc3b321f99054782e7470aa0aa9048387c1c3b761e7b0fa385d9c2d2e1e450b5e82e4c4a7122ab9a5582e3c479628b29a55c30042d923bcb04a08e4cc2b761fbb063d8279419b21dbb043d829ec1b0e1f470bb38785c160e0c970ba382aa43e0a282b042c878e415561e8b04b585bac42960d0504f0833145f2a0a5313594a0ae2d920a330b228791410d20b931b0882af277970d4104f28d72a679716a9199048f2e173a3dcb9e7a8bc346a1935cb84828336442961e8b0b6582aac1736083b0f8e82b242d920c331a86835747b160aa90b548dd942dba2e150fb887a0c4a9609c315c5878e418ba163305df859bc2cb20993041a879b24a972f0d1e7a8793c4c96168e90a5c20042d162f230b9082a024c97080104de8352c15560be10b9082c84609637b50f3e859643c71304b85ad8362c2cd61eeb0b1d8e40412a61ec495c5c270c19c20d2d10144f62e120e0b070f83876ec10f61e7b040385d9c3c2e09e70b4b8f3d45dea1f8f06968bad245173cf513868d432591733d318454d22e2d923f61110a821a45965308b978582c943c4a34b29785c30042d923c43107988c2c2d9e33f29185c2b245f3a36f31df982edc2f9e092f0657826bc120a1f4f04f28336459260a590b1c82aac3d561e8b0bc5820ac16762f230bf588ec4638a160905ca879942c513bf3860085b2467e709410fdd821ec160e0c9714f982aa273e72a9312d94a7ce3e3a21f298f9c20ac2c5121f385198df24714a3f609b79c30042d920a330ae7825043f76087b05838325c15521f1d1be48850c7ec120f38564830cc7266391d1a598be7413ca0cd9069c82aac3d161f4b0535825ac2dd625b3133987694174a0bc91011499ce2d922fe30604891cc151e0b9d04648e15469992473860085b24128215bb0fdd831ec3b76087b053d8361c3e8e1e17058385d1c15521f0510d9496ce137a0c330ff18204c198921b386828331414a61f1d1359c5b247ec217d3043487e4c120a2cb38fac8591269670c010b678fccc131d28b3860085f3c171e3f3384a082e746e6716c90add87eec3b76087b040382c1c7ec20cc91299c21a415513933860085b243e8609c317ca8c0cc1282385505548241c3e0e1dbb0f3d85d9c3c2e16970f5e8a0ce4ab216bc9819c56ec3f7637c90edd821ec3c2e0c9712ac8fd8267a70c01056485b241b020d41168987d1c118e0cc70edd85eec10f609070b7387c5c180e1f67048b82a1c15523cf5177a85aa417e22e530fcb8313c1a9e098f0ac782e3c191e09b70fc78789413ca0cd904e18bf8c1a5a20291d50824242c512e5385928f10c7f2623231bc98814c2d3e0d1f04828b6643cd20d5d0b6e8d64c163d205397ce8964a7f27391d04e187bda6f270b3f0f6f824145b321e6906ae85b742bbe3593860e8f38a4b2709bd06198279419b232930ff18204c2b7e0cc504e18aa4e6c9216ea9949c9eb4592609c30f5f4b24e1002325d1bda8ceb27127080105408262c1b1608cb0b358ad226e2716eb0f7587a2c1b160aab05ad8ded41a712d138f8e8d4341aba25cd10d68bf0c642521138400878242c120a81199085a2c103233f49909ceb34164a3c431191824144fc524138b4582e2c3d16178b0ae5828ac79e12fe3869c8ca245e4527e38400826f418663ce3053e859f43fc608130b9982c3c2d3e09e5066c833142dd61eeb0f458362c2b96098b06158c0b279c70801056489d8c11020c8104d8856c42c1e391d04a488a246f6927639fd18327c159e171f0f0f876bc2d462b231be88b98c2f161f150515824ac53792e63840082b247d8a34831be88efd4638a0a810bc5828ac2fd623b105ca835243cca28f09fd1c2004159209bd17ce8279419b23b230b6a8275417be163f068085ef410fa1faf0b518828c3d16082b04b585bac14760b3b179183414198a31c50b048254c757a28050b144828e15562a3d069c4bc8e12d616eb068282312764727ad1591c5b0c1986357c9191c2b24186609a50ad287694174a0d770f678267c1abe08df05e48287c120a0cd905d785a8c6e8637b505ad8362c1196166b0f758808e569237a904624bf0e15920c3314a1826942b4a) (ReplayFast.packedGroup 6 0x1f071f6b49f3e2ece1ebc9de7c78f412c60c2c99e7c5b9450ed23cf84de830cc6d9e0ab3059d87cec3d16178b049d85d6c4cae09d29b67c26f418660ba30b79879f4651e09d29e67c979c12b20b389a67c7964150124cf8ed58e33e2e7231b69467c2d741ae530cf8619829ac16760ab3063185f943bf13b4f8f5e85af4669f0add1b0848d3e10020ac904d8876c41709254f86738d93c14f609d110a7c77ec15613e4f861e82c742d79364f8bb38339c3b760a7b0efd82ac42d621dd116cc4d13e2d921e9d11cc8c6043de2087b0503823242e123d8f0554886a45801338f84348ed5c2d613d8f8b6487bc4155209070edd8f214631f176712db4863e77d20c329f47c76ec12ce17671dcc49a3e2dce1dbb0ef34aa3e622a0c329947c97441ab5228f8b64828cc3f660a150f1e8582c4aee1d970edd85eec3df60bbb06838cd5a761f0c0111cc8c60410f63e810b40820844931250f8b6487c5c192e16970edd821ec3cf61efb0fdd87c1c541f0ab111ab8d802441f0ac90619876941609340f8564835a449e1380f84de87f2c50e20a4b04c1834ec13a537f78b468323418d93bf784de830cc2b960bcb0fe587a2c2f160a4b06ad82f6c1a76277704e94fbde3bf60c3d053d8339c2d793af7840082b24136215b10f244f3de2d7a1ebd1a7bc58f4628524f784de830cc1ab60b3b193b483de15523f778b5e89684120d37778b02878e24eef16f30b298d9c42dc5337784de830cc18e60d13132b85b8a4aef0a330f8b8565c4e6d31779a0b858f46f913e7795408b824496d36778efd8ff8414f60add15684c9de71621e7c913bc7a2c1b1630770475829942ce20984943bc577419e530778564820ac2dd62e670b144dede168e09c70b8285f12576f0a650b144cede3f660915066a4f6de5a220bc696dbcee5c196135b7986085af24b6f0add0f5e4e6de5f2e16bc94dbcdadc180131b78619829ac167620d6975bc5a8c796d36b7855885ac43da22fa8955bc2cec656f26490af148ade51ae0b3a9e5bc778c495208789a5bc7aac3c7124b7860082ac46e2e1ed104a0482de2c2a15d1066a89e5c156127378b0587eca766f09070f83876ec3cf617670b4b8d4de69b20a32929bc30cc53ce1e39055585aac3d160d8b053582cec10d63f5705598259448cd3c37860885f8412813437864b890de50323f609c1bc59a419a928378643879a2606f086b1fc08778a7faf0c01051982274682e09410578833244e2e080711a0857743b760a3d1eaa4a75e1112094098ebc3224128121d786c5823aa7daf0c010b6482ac42d621ed10ae88a66265af08c906648f35e18020ab10b588318410420940946bc7a2c3ed530d78f8482aa241af0ab31fabc318c61412f578525832ec4651275786518778a76af1dfb183487af266af0aa911abc3004195a0ab10b588274410a2094094abc300411920cc905848d4025caf1fb3056e832f24caf09830f3e4e95e6e2e0c5104fd8b4841af13c578b648984410f60a07046485ba415d216bd066a8be5e15ce1e7b061349e5e104e3b97853d877ea572f0ae9066a4ce5e2dd216bc91cbc56f43c1a1e4306864d65e15660c630efc4e65e2d9215bb0fdd876ec10f608070bb382c1c19922a97929987af2652f16c90ade828cc16c616b3050582af414d209dd0f3c835e45e2f0a8304d14dc5e18a216b0938bc33244d223f60958bc7bb43c19331785198241c1a0e1dbb0bdd82f1c2ece1dc7066a85af414160d14970bc5b242b761fbb0edd821ec3df60b071e0bc5ac42ca20aa89a0bc5b2414661fbb1be4821ec147a0b07064b8fd8450320aa89df3c2b2413f20b951bd48234442120a489af3c90842dc525e78400827845ad529e7848285d3a63cf090504ab4879e3b560a6b1ee44bb9e120a08769b73cdc4c118926e7848282eba75cf08010bb082b84150122e78f698b0343fa221c69a73cfad46f6924e784038281c3c0e1dbb043d879ec2dce1f17047385c5c5de92b679f1a82a0266cf16a3053c48d9e124e0b270b93876ec10f60a7b0b7387c5c11ce0b17177a4b99e2c1215e504624999e13861ff49d33c20ac14561e8b0bc582aac2eb637b5059c4919e154608789c33cd9242d1528678bd1879f260cf0c010b64856ec120e094105548350467952ba79b898da9c3d160aab069c87d8c6f6a0b5b0bad8362c2f16166b05d58be026d4f1dab0535825ac147617390682857e4198a1fa306318254a714f0cc504a987e8c3dc61db90afc4bc9e3e7631c49b93c2e0c2bc5272784de85a2c17160c4b0f4585e2c14960aab0aed87cec11b60b3918e28f89e3cfa0a030ef14d89e2d160b8b062587a2c2f160a4b0aed87cec11b631c513884e09e137a0ccb171a87a2c3e4633d097e3c208c3dc537c78ade859ec60661e7b0ee18570c7b8f15e705fe4b71e15920d3917f182aac2c121e8b18f94871e2d9230c7066a8b4a4178e08270edd829ec120e1dfb05548dcd42d9226151463c5ea42d6130c786028b22c4ed60b250b70877843ec22e47054c8295c176e16cf0ae785f3c125e0caf04d78241451361f4e9723c2004137a3f070b4c87a6413321599062b876dc3d9e162f0f9785abc159e09050ba7827942d4639870f4587eac7d0e173b06c58232c2cd61eeb10c34e61e3e960a6b0b758861e410e2b489f43c2b2418660c79043c85e4412ca0ab30631857e42cd61e6b06c585e2c185609eb186d4821e2c1208c49f83c2004159222eb10038d3ec162217110f88830a414520b370fab893f4120a095704f28336413f20a6b0b3587a2c1b1616a3055587eac2e760a790f1c8c7142cb23a7116844801e10020ac90640856c43b621fc904148583c3cee0905043b8279419b208c50b7587bac2d461e8b06c582aac2bb60b5b0b9d8ded4638a16e31ca1878e269f70801193d8327c2e3e0a1f0f0f82a04120a168b05c58312c3b5e1e8b0bc58292c3f5615db0f9d8236c638a37b50b5185b8c69062421058a8e9ee19f22a7b8b2c821e264f7080104de830cc40b616d50f6a82754133e0bdf0b1f821f43dbe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b0b7385c5cc84163a18ade856ec2cf61dbb0f3d8785c2bce6420aad0c26f418661e7d06ad82d6c3d160d8b0aed858ec2bc616f306a95fa8619924ea104645ba862e125720a750c30042d920c89279059a86ae420940a350c781ce5421e7b0ae185c5c3fa572a18ade8201c3c0e1dbb0f3d85b9c2e2e0bfd0ee187f4aa94315bd0add859ec3b761e7b0f0b8579c65ea1fd2a850c794cfa4160a18f568c60281430d1726108570c3fa56f2184f282fe29e4309410f8495c8615e20aa8b390c5b2414661ead11cc894bcd282231f0fd987c24147a20f6be90c26f418661e7d32908356c2de632b6b290c26f43cfa09531ce482d6ad24316c90add87eec3b76087b040382c1c199208c90f788c35aec431fff05db85fdccf820c0ebd10c7cb44a1d5a218f56821ec55014a21860088d9c49ce1e0d0464833242c4231d6b610ce3842d794c218ade8279c1a2e642185fe87f4c160617d2ac10c56f418ea0c3d0f06824342d7a17030bb397f0617fa6fc18edd85b9a9f83167504a05df06187a5ec0abe0c2584128167c185459d7028f83086311945ef06144a16a504db8dad4129173c18b5282294136e1e771b5a827641a7235f504a45d7063e3a7ac0aae0c214c3be217d3066485c5c3cf61e06a4e0c27142e2a16c4a8e0c7fb411920a673f60c76ec100d5ec19fbb9bb062d920c3d1674832243e123fd705545eb06187a7f40ad60c249411896ac18b8a87c54585d72c18592826daa5831f3b055958b064a9e1ebca160c7a2c2d1625e6ae60c2cec3e761e8b0bc58586c2bb6175b3c60d05042bc558c18b4582e2c3d16178b0aed8bc9c3bc540c1841a83032fe830cad12a785af2de83168b05c587a2c2f1615db0f9d98d02f683161b048d87a2c2f160b3b05ed98d06638a15e2a1a0c32b44a9e3e4eaea0caa044732087b0f7887eec140e3677197f5e506195a4c80aca0c2b7479a96941954089a44119171418bd18218cec820ab2a0a0c26f4181a253504065b9063cfa0ba305595d906137a0b3b0f9d87a2c2f1615db0bad89c4294830c010464877a4100e17d114905f1062b7a0a3306098584c11d974418f3e82e8c2bc5644184de830cc10c617a305598a9043cf9704184ec879f2a08316c93ec082aa4120e1f070edd879ec2ece16970f5e96e042d797b8197a285d9ab7032eff05195ae0612c2082ca5c0c56f4cb020a32a9c0c5b243c2e798116885f60618021fbb05038232419920b0912205960618260a130be95e6062d920d170b8b821ec3cf608e70f0385af42dd208c8af40c9d5c15656e818b648291c2c8e1dbb0bdd8241c180e17c7055492a06572e08c8b940cd604199152818b6485ea414d20cc90f5e8e384140d4c81aa8082d54890264818b528253a890316a505a785a3c2f1e0a8f3d80859442d621efb0efd876ec14f61f170673828cc3e3a35650f5e5ec063e3a6b00ad80c5c343f996b018b648aa0410f61fbb1c7787bec3bf61dbb053d8241c19ce35b6aa80c56f414665e0122008304c14260b4f054582e74550217d3043d8345abc0316c90ade87bf413fa094f054582e745502087b0fdd8281c11920cc91e6b88c7c3df61dfb0edd829ec120e0ce719cb82aa2880316c905198e8fc6e7e2aff0bc78777c15163ebf18c0894bc4732087b0f788281c1a2e3677046482ac419d20aa90483876ec2ece1ebd0b5e8bbfe15ba0b6d0fd987fcc2fa52aff854588bfa65ff3cd7046448bfe7d7e3181043d87eec140e0b4704e38adfc2d1e0a6f11cc823243de236771e6b4adfe180223bf0bca833942eca38af19578270c1a5a170505588dc5c191e158f0f27826dc3f2e0c4f05c78353c2ea2094105028fa8418c20a6105e28263c13ca1e25066c8979c1a72328910f348efe6d7e1651118f85ac4473209fb042785eec2dba28369f5fc5a74173a084e9b5fc5b245e7e084f0b4e8d9dc45723e770558833543dd20aa904838cc5c3b76318f16d44bcfe173a20ee9b9fc5b242b7a1f7d0b7e828bc151e0a8b0f4e8c6044732087b0f788281c6cee2fd9046482ac44c7f0ce905544e8fe18021dad12b789f7c1b020a8f054582e7463022399043d88c7c17f608091e2b89eaa4fbf329f0b4785e3c15162cdf0b2885ac43df609fb0efd876ec2f760a7b0fc387c5c2c8e1fe704138339c19aa381f0aee89fd259bf0c010b6488d7c19aa0bc70413876ec14f615bb0483877ec15520ab11b8b8980246bf0a3310af8dbbc156216b119f7825447fde1fb290afc30042d920a3305b185acc633e20b7057487ba42bd20ab10f7d877ec3b760a7b0add85dec3f0e1f270b538205c19ce08b9055e87b743ee6170d1d2b82504185a3c3106b14c67e2d922e1705548241c3b761efb1c774ea7e3e3a16d30bf64ca7e2d9215bd168f85df415fa0a8b05ce8c60445722399043d83354140e08c9057488c7c5fb20aa8918fc5b242f52338e968fc5b2415160b9d18c088ae44732087b066a87eec140e08c91e6b82ba43df61dfb0edd829ec120e0ce7154b4e07e146621ef0fd9822e4652d3fef8b64828cc3dd20a0b05548fa3c120d33ef8b6487c5c2d2e1dbb0f3d82f1c3e0e0cd50f7482aa243df0a331a178fb84765d36ef8b64828cc3df61dfb0edd829ec120e1f1704138cedc155138ef860082ac46e2e2a889077c5b24630223991e2b821ec15522e1705038241c11922d6f8edd87bec79ad256f8f2a87c746302252f18bb821ec17f60a0705d38799c5f5e2c6f0bc7856b47b5d2c6f860085b24473232af0fd482e0410de176504044bebe18020d810fa782a3c19ca1765040488e627b5f0c0105198cabc2d1e0ae5067287ecc7fc21f53051e82ac46e2e0bed063082502655f16c911cc823243f5238af1e6b492be5eb208089c57c28cc3bf63fe1053d823cc55a12f2f8b6a87b5417e9272f91e88576a765f20b7066a8dcd4104e1ed1053d8853a6a5f0c530be9494be3e2e16970edd879ec3df617670f838f2026c5f1e8b0bc58356c17b61de30af187c8c50cd2c2f9d7b826da685f1f17064b85a5c3b76087b0f3d87bec3f76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0d3024c5c0c2b6940498f96876ec4f9d5f89863a857b2df130ac91014823442c515789861982acc4a922ab6bdc4d4a4418655b89845a82ff2d7131e7505fe52e26180215bd051987ffcc2e21eff0aff824dc181e0b2f0f2f830fc3cfe1605257895024ca6277d1364485acc3ea61fd30be982c0c17fa57610f218335414164a8904a083224a3814a8985dd831ecd24217bb053d8599c2f4e22d4b644c56f497a25c090fe985f4c16060bfd0b64856f4146671b10fe9936c416e60b9304a18790c14866b090edd87bec100e0cc92e848a31ad6130c010add8769c14ce09410ad6832242fd95d09860085b24199208c90bd483224151209410add82eec3f760c7b0edd85eec10f60a7b06c38291c178e1e470ee38599c108e17a7046c833542b5a0b79068a857b43e721ecd0ffc570262b7a0cd305fe8564cac615409860085b2410d20a6906648201c180e0a070f03876ec2f76087b0f3d856ec1a8e1da7053385b9c3e2e1647046387f1c2e2e0941066a834842b7a0a330fff83224ede21fb30bb987dccc6627f91041982ff417de51510f81834942d7e0b790696825bc2d466570bb78c56f41466080b050591e843fa61e430ff652bc62b7a0a33057883324100e0c0705038781c3b7617bb043d879ec3b4e0a670b7387c5c12f60c870fe385c5c19aa08510f349cdc42ee61fb304058282c8f421fd30f21857b412da15acb9b8c56f4106671b105fe87c0c5bc95d718f628ddac2e754d71afe08201aeae3362704de555c62bca0ac4b2b8c20043bc658c105ed8979c1502178b052c89722c2e37c71057883324140e087b0fe39ce4419a956718564830cc10ba0a5d37c8859bad4e315931250833cae4e315bd056987f4c12860824be38c5b24146660312098976c42d6642310ba995d84dc220cd50b78828543c2a0cc904038301c140e1dbb0bdd821ec3f0e0d4705c38591c118e1fe72430822e43e0a0a6904ee99e4459655db1ba989d6c489614db18ec992f42eb630a3324d88fa0410f60c970fd985774586949b1b358946c2e36323610ade546c618020cd306449b844128215dd19ea856eaed631e250692823bacd630a330b7883324100e0c070edd85eec1a8e1f17046387c143f660b9304a2532c6100209bd04ac87964770144b18600828cc119208070503876ec10f615bb0bbd8571c3e2e1fc70473825043f660cd50aee832f43eea1ecd06b08b2643fb20d14b198c334cda6217d30ec9856b2da630cd3047a85fb2ea6315bd05fe994c62dce09e70af3876ec10f61e7b040382c1c2cf67ea0a098c56f412fa423125e88564c2bba5631bbe88928419e63ed50f4b8265c3b7617bb04838301cfd4142318b64828cc2d665ee1040587fcc19aa1fc70613821ec3cf60a0705738332410d20cbcb018d1444732e0cd533889f442dfa3094116a885cc2efa30c010f0b85c5c3b761e7b0add8781c73014bd186009bb44146553d18fff858b499a26dd1069685afadba315bd0519927442b865ad1040585d0c3f6628d5048652746180215bd051982ff43b865ad104059bb463f661f17064b876ec10f608070fdd8e602b5a30c01235087f4ca94208c9058b8250412c20a7b0b938243299a30c010ade87ffc1a5a16bf37a887a5c132e1dbb0bdd856ec122e094128a89d54417f96f518600856f4c6a20bfd0ae19d544128215bb2a50876ec2e860927048658d463b8651511c1882c5c1a1a4d51853d85c9aeaa30d750ae1824342e4e0a7b0b038a602d2a315bd23508a1d4a2a315930ee1820ca82a30a330fff82bcc142a080b044f91a842c4a30210b5f8979c19b20d39055587aac3d16178b06ad82cec17b62120a628c56f414667f9105c987e4c10a61fb305fe856b41416080b0fe9901463c8615ecbfc8c25147d0a1f04b7c8c5a8c3bc67d910fc655e462c5a4590b3c8c56f414660b6306bc879e43ee62f16b9c8c32b4ce215391bc608778ac7231de30bc69f64676921ddaaec8c26f418660d5b059d826ec59e21e7ca2c8c5ac4156209d116cc5a6461aa21ddd0f345c6463d1a1de2a8c8c240c3f0a1edb042582baabd230d8b0b5d5ba4615920c333e488578c2bb61e8b041582cec13761629237082acaa52315e332708d7242bb57c91b8a0830cab9230c7504865b246146609070f83876ec3cf617670b4b85af43d7a1e3d10085c246146608e7064b8838419797f1185199a784e82247e13b88c5dcc2fa5571185e187f4ace235b11051951c4619923f9504a256c46100e0a0711a0876ec10f60a0b0f8b890dafa2316c90664821a43d7a17670edd8241cfd4145118b6487f1c184e087b0f3d8281c15ce7280b088c5b243f521669138b578462b6a1e0cb708c5b248422087b2430821a42dba0cc906038781c2f761e7b050b85c5c6a5d421185038585c1a2e0cc934b085f4ae82316c92808821ec140e08c9057485ba419aa2f97065e540462d921fc70473833542bd20cbcb7f0c7eec140e08c914ab85c2411dd47e18b648eb848bc2087b05039f60411920ae9066a85f1c184e17bb0f3d8359c15ce0bdd065e5178614661fc7064b8cedad3c316c9068b85c5c10f61e7b0fe38781c95015ee18b64930848f42087b0664821a490c146e18ff287f7417e55ae185498a33ad5c316c9049e87cb42d7a17670473876ec10f616a70503830b419d208c8b270c578c17e622c50aed56386180216c90f8483224155209070583876ec10f608070fdd8f3d412815761860085b24178e17c70fe3876ec2f76087b0add8241c142e0a07068b83324119217d32bd08250416120aa90b789a5863de20c52a4b0c3324fcc208c8a8b0d79845801616194ab85bc415517e61b53085b22bcc31f17064b85a5c3b76087b0f3d8201c3f761f073f505a986dd423e80a530c2a2411922ee90fe2589863c2e17170edd879ec2b7609070f039fa82a8c31f651c2a591862bba1f2d1fb05e1862e12088933505a186151208c8a430c28cc3f8e08e7064b833544dc20cbcafd0c200413c20c0d04e082ce2af4315f104f88314a8f4315bd04038781c3b76) (ReplayFast.packedGroup 6 0xad326b8591e616c25878a23cc2654f0f30cad335c561e6af721e250f3b901e43dee6079861a8e32280f315bd30f4859eca9421e7b05698f71aaf732c4104de8776c17b60d8b0bc585e6c3d56091b059c996e43c0616030b36857da9b7315db33cc5d6e615520b0904a0596e6137a0b61059c821643c0609590b2c8303414ee08770f7b877c410a6176530f4886641a8966b984de995642bee4bd9064c99d6410f61fbb050382c9c13ce0d17385c8c71499321f3b0b5285e2cf1b2175b05b0970e43cf970b984de9b8e4a6721e7d06ad87a2c2b9616a504db8252416c236b50f7b96ce62b7a7ba9389c96e241a1953398ade85ff417fa0aa50b52829dc136e0959349c87bdce2720b6110c482522d27336b510c49ef02e2730c0111cb9eea4196a090d2f1cc35d412816e3984de960e486b21ef73c6c82d841a5a5c39351cc79f41ab61e8b0aed8778c2bc60ca312a4570e62ffa276104898214c14ee09590bc294aa41671583984de826dcf7b209490ae585f2c3d16084b06ad826ac3cfa0b390bfe8256443422760bdecc2d846d6a4ae90f7b52f663d0679d905f4822641aaa3741161782c1c2b96087b0f45930842dd65858bcecc56f4fab26759043d87eec140e0b2704f38345c17fa7cd92b6c9cf043ded56d9845a85e4cf75208a505e9834343cee0a5305b0827646e2649c0be6cd436486b21ef73a2c87a2c155615db346c9e36619921ef128205a366137a0b61069693162a1b309b727ac8dad4129215cb0f459d1629eb31ef70bc995d66f7520832b3acc5b2414660b0704738325c7ec216bd056e85b74c1d14359b0f49ee62fab331c5264c85cec2d4a0d8b0f7595962cab309bd258c83264ab32465918e285cec3e7616a506c585e2c3dd6175b0f3e87a0cacb316c9222c828ca8cb309bd2bcc82d842d4a70590f419be641a5a74590f4582aac2bb64c599b93834e2e8b316c9051985bac88b35859294c93082b0b30a530b6998aa43ced705984de879f41ab61e8b0b0d9de64df331ef718bb987a2ef330d2d206055e668f3277c0b3ccc7e8c2bc5479984aa9d882f73316c9127388d9c95d20cc90464821ec160e08e71fb085af410d216e9055455666136e549905b08dad43dee0c010ade94ba4d53209551540821ec3f7609e73dd49da661a1a090d0f3a825d4f5330bfd055a82502d53316c9254cc28cc95d25299843d82c1c11ce0c971fb08d3dc2d794c998eca934646389549984de825242b961dcb05e585f2c3d160d8b0bc58212c1ab60b3b0bcd82f6c13561e7d18e2834e4170616e31bfb8578ad63316d3261052c662ffa0c9918bb878d4aa321d9518e297da49a330b3b1e448b0baaa337be905b0924643dee36b50b529df02923315bd29749dfa4ac3209553050821ec13ce0bfd3dd48840aac33676905cd85e6c3f361e8b06c585e2c2dd61dcb0b558776c18d62c2f356082a54a03237772574821ec55022ee70451821e411f216e2a80cc596414722ee70462982843cee087b35b45dfa62b7a16a52510994c4d7117be984de97ba4129209b70b5299da42f360d8b0b558776c167209590501829dc3bc60d2d0f7b8939cc3d20cc9046485bc4b1c161e98600820442c220940af74c26f43b9617cb06c58212c2f3609ab1a44859b2b5d308a533b45aba610f64ae984f38345cff5152e9859388d9c10f609551540573a62d920a330b738279c3b76087b0bb382c1c192e3f610b5e9c3a613ba1edd3074c8384155140e98b2c8228c12055f6998e282cec2d4a1e8b05cd99da618da166d06ae8244c5dc16b6984f38345c114a7fa8a9b4deea4121963698551829e286d30c0104de856f43f760b2704f38345cf7527fa9048683434154a0b5727348dddc12b21e7d0f41979a617fa0ab527e0539a6137a09d9051c879f42d261f84bd34c7b6415015a6986198cc843cca0b950bf282acc58360aa3067c85b8ad8d309dd1faa531a6180237c72a34c7f8490d16469840085a2c15020d711dfa82d2290d30a1104a05c1a63cb209590540901a62bb21e7cbfd4c56f4f75240a127d4c20cc121a0d0d0ba185a0c17f97ba9997a856f2b75309e5066c96b02975308010fb085b84150163a985fe8564c3f657da98f5688ae2bb5316c91308821ec140e08c934d487c242d926c9105545a6a619aa3c571edb5c6a62d920ae930d4c2aa45ade0906bf54c874417b55ea9b84882394e8214ea98ba082a02ed530cad3be055aa678ae2d10b354c578c4c925d90bd54c2f6418855aa98600856f412820961382454aa643ae16aab154c2764938142a98b64878a4cc92169504ca85654c6927729065695922f1530b850fb5823ac3d160d8b0b458356c2d567bc8bf94c583c14ee234f115b8b902ee530c010b64856f43ffe1eff0aff824dc181e0b2f0f2f830fc3cfe31c5059d87cec3d16178b055587dac1716175b346482fbceb920c710578821a43f5217a935e483354f7927fc92c1482324100e0c070f03905443b7617bb0f3d92f442b7609970b8b9a9c412820bfd069087a0ce3624cb13014560a680521efb0edd856eca05309072750580a612261f84a014cab242d617fc9860085b9c2bce1dbb0f3d87bec100e167b37e85ef26100246c904de5af2618020bc70fe38209c3b76087b053d856ec140e1dfb37e85d726100209bd0fff83324100e0a070f03876ec10f61e7b0add8241c2b8e16e70afd87f1c2e2e52c90b5f91b26799e25e70f3e834e4167215d91a6754b2619ea46a1156485b24146616b11f6b831a410a20cd536e88202cd2a20d14b464c5bc43eca0cc904038301c140e1e070edd85eec10f61e7b06a38769c14ce16e70f8b8231c3f8e1717262883352c693162d2b2497522fa930b930fd957526f2920cc904038281c3b76087b0afd95e42f29316c90578821a43f5217a90b5887bec3bf61dbb053d85b9c104e53d1066a55926c2226030b324c5b2414664b890bca87ea42dca0cc904038781c3b761e7b0f8b8565c2e2e1fb30fa987f4c8f420b3d1c48561262d0668498b81820ca909340490f8b5c126121a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b6becac21ec3f766b64b6cacc5dc15126b6534a055656137a469518e282cec3e761e8b0bc582aac1936175b069c82ce4ad2a16d90f3e53a562d460956bb4ac56748129569584de8280c9a294695bc8a85f5c19323cc92d8a826f41866771505459a25415561eab0f4585e2c1ab60b3b05ed879f4de2a1de2b44ac34e42b3a40950452833643ead4095a63488d9cd5d22a80b78ac578c9e2b0ba311945dc569cca31e6ab8acc33c3d1615db12a48578ab62b09bd0f918778c3bb60bdb06c585e2c15361eab059c934563c06178cba8ac77ec5da20a7b04ee8ab42f22b09bd23f2876f4a42a0c03050182ce415561eab0ad587a2c2f160a4b060d8356c16760bdb058d8578c3fea6441043a548563bc61ddb06c582a6c5f415c1584de950541b060b831cf055056137a15e33da082f6c101a178b04218fb42e02b09bd0ef18e9a42bb60bdb0f4585e2c1ab61eab0f3e8210c1a7147e5aa7c9af94a3ca15e2b5f2c26f418660b8305d1834e415561eab0f4585e2c16760bdb2f4055796187a16a535b297b02f3cb7d790b5e567963e4e16a70b86830b2e3cb317735b2547962bb61e8b06ad93c92fdcb4065040082b24beca0b110448830a4196e09c93072826f43ffe15db0eed82f6c3d160d8b0bc58356c3cb61eab048d879f41a7208430ffa9be44106a642504b282372c1cb1de30af182a8c4a915f65bf3294d9416720a5925b255d96482621131a0783422f6cb31773be09ad96786e0c00a5b2c5a8c45521de2a9b2c7aac2f1624d8a1b2c316418ca0b392954836129acb0801069c82ce43db22f34a2b2c26f42bb66ba511e85a596183a085f358c821ecceb16165845282a9411dd7e65856487f24161e4e659e5a93c92eccb2e41057995612cccb15bd060e829fcd63272250b699c6c41286626584298deda84cb0ac904de830cc3cfa0ba305c1834e415561eab0f4585e2c167617eb0559826942b4a0b94a032c2b24137a0c33042e82974186e0bf7047f9d6943cfa2cd935d2c20042bb60bdb0f4585e2c2d161eab069c82ce42bb22f34bad2c20041ab608db0f458292c15560c9b0625834e416720ad920d2c2a04fd4b080104e082b0417194ea58b96973a4f24956a58f558b5a46fa146a58482859bcb54b4f253552c228c2cb23b10b952c979c2d160c4b048287a2c1496166f0aed8236ca94b1de30af18228c484178a584008356c11b61e8b052582aac2c360c4b069c82034bf423df4a792c26f448421e7d0af185b64fd517b258b64832b4d64b16bd0f1e824f4898a0aa8b192c30f42d7a17670473876ec10f61f172a92c345cca4b1fd33712820caf24b384133ac85d9c10f61dbb068b87c5c824b1fd33312820cabc4b16a306c65b8962b7a0a330fa98334cc75166258ade828cc2f261d9305fe85d4c3f6572258ade8279c1a2e1fd304198334c62816c258400820d460820b8caa12c20d41b196425840082b243e020b110f8882cdc196e09570b51829e43f56086b0f458362c1ab61ddb149a8778a8f8b15db05ed87a2c2f160d5b0f559ef22a78b0ac906ad85d6c3d16178b05f5828ac47622a28aae2c5b743cd165c59bda8356c3d1615db05318278a938b1de30af18328cf92161c58f568277a838b3d311bda5fb162c0a6144af62c58143bc215e337a099b12ad8b0971054059b1617b678c523225eb16146616dd0f5e85d9c3ece1dbb0bdd87c5c132e1fb30b728764cd4e22760aa62c30f416ea15eca262cd0dc146578c59ab49ed12b18b082b051587a2c2f160aab05c585d6cee897f4585a38331c3e0a1e44a7a2c35041501774584de92ea4ce8b0d3938209ed1610020d3916b49e9a2968b16c905199951415526fe1043d8325cbd521fb3047987b74fe21654585198241c3e0e1dbb0f3d8785c2d2e7d490be9585164482264927c25f916d88a0cc8af22c20ace70a1e8b0aed8b102ac8b0c6135c0599163bf61f30a322c26f42bb60bdb0f4585e2c2d160d5b0f558979c3cfa09d9069c5b116c2c216c8a622c32b44a1d74458b649f6043de20aa8a222c2b2c704e0a4b05d187f6c2bc57045b3ac821ec140e0d173c6c5fe16195a3b0eafc2c5a643d321e38a7c2c2004137a1e9904cc8c6da8f0b1fff0ffa82034106a1e1ca5c2c281c92c1738584de820ac14561e8b0bc58576c2eb67440a6c2c7cb4b0417585904083352ab0b08010564826f418660a33044083204136215b10ed882ec4176e0cf720428294c13e616f30f798578ccd520bdb285085e2c3cee55a10f5587a0c3f0647a12610821ec11ce0c970fd99fc1483f248853430826da910b0c3d065e97c1415ba15f6a042d9c1444817f0585b0834e2be0b0c1d0f7b87cb446ce6c21257459c16137a15db05ed87a2c2f1616eb06ad82f2c3d561e7d0f4182e8cc80a1e772202826dcf40a41f90b64828cc2da64c21043d82c1c11ce0c970fd9965042bee0c1d0f7b87cb47ec279f90b5e5e81616c20a490f8a9ee242fba16d32610821ec130e60052b2c830543d121e310ef4590163bca0ac4a202c79dc900a0b610b6c834e2900b0a89046485b4c8f4160058b64828cc160e08e7064b82aa450320cbcabfcc76ec3c2d67f9860085b24151216d323d098e8498421f49043d85bc413e20b0704c382aa412820c150b1e82e843bd179f98b1e85774155169f9af48835ca93f309bd30fc82612a3f3160520fc587e62c060b84a0fcdcbe4136e46f90faa8b00495f27a210f7b59be6796a2ee6a37cc2c94cd721f2d0f7b92be66d6a5f78b97cd4584fef244793c3c834943c4a0a770f3b993e4a9f36a3904de593e618021e8326dc87a2c2dd6585923d098e8411923cf514eb5fde62ffa6d78afbcc26dcaef2477904ca93262aef316490f4a825228ef315cb05e585f2c3d16178b04258356c17b60d1b29c85f5e62d9270e905195b5e6e2f2162d335c82c943c4a09b70f3b834b43dee40793dcc5c5e688f20cad335c82c941a4a1e2504db829dc3cee64792e3c9ee642bee1ef70b1a96ba42f360d8b0eed8b10284f31dbb0b6383092b8f315bd0ef8957041992) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae30bad8e4d29cdb0b3b18e2936d4ccdb0c0d0406828d483195a6d840085814a75a6fb504ca834949b6a0c0d0406828d4831a0a810f4585684bce9446d8564830ccd45a1f9d042e8317414ba163705fb87fdc125e165f0fef82dfc19fe1dc93d568782c132a15953b56986b4a75b080104de9e2943cfa6e0d0b0d8786c16361e8b06c58292c2d160a9b0ad5834e4167215d920d2586b616c20c990ef08313c173a4ead8b529daa2ed5b0c351fa48b60485820c9abd56c32642c0a5cad0f91830d47e921de312f3897c42bb55cadb79682d842bc272a512f385a2c3d16174b064d82e6c2bb61de30b519b094177e4c45150090d02de5b712d28968313c144a1e250b8f82a2c173a752d04829fe14a65b6b653196c56ec3f761dbb043d85d9c160e7b24ba96c59bcace216a305c88778c74d215db0f4590632e25b0b252896c26f42c0a78a50f3e9b83412360b1b0bc58292c17b615ab262c5e8b6100e1f07317a5a8b62c0a622ca516c2d7411260d72a916c794cf551622d840082b24ad9a1eb104d8856c43b620bb10fe485e5c176e0b77067b85fdc3c1e170f0f0092be4171208993b6682d84f79a1e0b04ca85a948ce97bcd84de981e49b6a0c0d0406820d42bee1e9d2f669fb342bb61e8b1f9085bac3d0608430bc19705493820a250692879dc14ee0a8b33fc5fb365a6a09bcaf66c26f4176a272f24e25db362d4a56f4ab66c2004159209bd061996534ee9a574d0ede87c8c186a0bf504508979c2bc209e129da85a2c131609a505d287a2c1b16174b0fd58326c2bb60a1b0f718a9ecc4ea08cd043a5dd368582161aaba6c2b24137a0c333ca685694174a0bc912f38578419c2098b06258362c149608cb0b358236c3cfa16d915a45e536df6a25e6aca6c2004137a0c332386981e4bdea478d37da936d4181a080d041a828d4831a0a810f4587ed4134216a10b65878ac2bb61e7d0ef18578c16b6175b0651826343d1a0d8b0bc59a8341a560a2b0af9877ccb0ea0ac90f4a8325411d2162905d482c941a4a08f0a3c6c200415920c330ad282e942b921e33274683034101a0a3520c687a2c2bb61de30af19050416b608db06c58292c2cd60c4b124482a02831b080104de85a2c1ab65f74a746c2004137a1fff0b0d8786c12360b1b0f458362c2f160a4b0b8d8566c1ab60cab054d85e6c3cb60c3b05ed856ac161a1e7d0ef18578c2d460b83069c824e42e4a0d2504c982d64146a16c120fa9fa928e1b080104de8782c12160d0b04ca87654cbea6a0d3c52879f4dc1a161b068d82c6c3d16084b052585a2c2f9615ab069c82ce42bb20a810b6082d2488196e0d8400826f4181a080d051a87ed41086386705405a836100209bd061982accdf6a0b3b0f9d87a2c2f16161b0bad83034feea080ca206c26f43d4a16d70bbb8573c2b3e0a5f05af8337c2b1e78a5064c82e743cfa6bf5137385a8cd74a24210f715afd6bbea0c0d041a9d70410be6b650656895a2bbeb161b058d87a2c1496168b30fa597d6186a0c0d0b0d82c6c3d160a4b0b458356cc3eb15ab193a507d6135a166d046e57bd6137a70750b0d8d8bc123556f5844e947e2cdeb0b0d245a879f2f5eb1dbb043d829ec2b760a070efd8cb5ac5eb1e9d276a50bd65d521efabe7ac239cf6495cf5861e877b2d9eb16c9051985e943f4a0cd4b27ac3524169278f5840082b242ce209711c785c3d615ba1d930576583d63ea60a3d0af65fdd6146a5f758f3e87ed415014f75baba85f32eeeb15bd05198284c2c26167f061e87c7460c23e4eb9bac5b24146617a50fd283354187a1f1d06568e6daeaeb25a10b53555d6180216c90fd8821c43bee0c99065685a74187a0a8b1f27881843bd95e75845582aac2bb609390ef185a8c16b14675840082b24136215b10ed882ec498ea09b6b13ac2b243e462d8117d0876a43f214c7585ce9fde488f270152e608328cecc95875a9da8979c186a77b4b83ac2004137a0c0d0406830d4146a41b4b7dad6304194647b4bbdac26f4b82a78a50f3e51ed618660b8b3ab89bd042f160ba3296054ed6137a0c0d05fa8979ceae20d8337a0536d6137a0c330b0d8246cf6821e8b0bc58356c16760bdb28dac778c3e4678b4a0dac5ed4176a3b80af5ac200415921fff0b8087c041a220b110b8887c4411220c2905cb8295c15ae15d7051b824dc2e6e0ab70b0085814e16964b584de830ccf16b4f150f3e562d6194644450559522d63e46178cb85adf15416c25ed5064c91b54d86a1e0b044a85a54132a31c5059d85cec3e761e8b06c585e2c15561fab0fb5859ac2eb60cad229a8c79c3f720a3904fc514d66302087b0fdd8281c164e09e72d1a85a94154a08a50fcb82d5c3eae1de10beb96ce4106e0b7121b4568d62d9240950beb87784e86a1f970f7d8cabc855256a8b61ad10d4986b1f552a6a5d0d63bc21f97197f88e62886b0cad21ea9ef543bc21f9729ea97504630242a9041b821ec3f760a071957820d45e7e4e9531c85ef562fae23672574821ecc14253d598f39c754ae2943d584de82554ebaa6a38b6eac7af41aba0b8cbaeac7a0c2d4a1f970ef085f5c6302087b059393612e3ab096531b482a8c606d41d58fd9878f4fe815ed58bfe95b52ddab0b5528b053b56e88a0cc8bb6ac5a94f73156d5864c92b548dab159d05ce85f5c3bc21f96a56ac7c8c81aa44d50ef18776c1b16086b326a8c79cceaa54d5a6228b002c9ab1659063c513563c16169518e299d54167631e70f4587eac14f140d59e648be84186a0c9b31c887a2c167631c4b3aac56f46302087b0fdd82c9c13ce0bfd3d2a85a54132a31c5059d87cec3d16178b0fb58326c2eb6495517d0902542fad49558552822942d4a0b570fab87e5c12b21de11a5b85f5ce272083705b8939a2f4ab1de30eed8362c15362fa10beb88e5c3faa178cbe2ad5654144a09950b8a832543c4a0b250fab87e5c1516089905ce9ae54f72a31e70f918778c3bb60d8b054d99e545f423cc8b3cadda545f4217d6bdcac228c2cb23cb6b5cac32b4db2a31e71e5a885244842) (ReplayFast.packedGroup 6 0x9dd0f6e82aa43f66161510188d82297070801053c82b0410f163839bf8877e287070d71052c8f4a2bb071dbb0bb39360e3e3a20c0bac1c5b2414661f1d1e7b5160e15ba4ddcbcc1d860c146559838b64905f4fe8271838b6e8c302a3070d2d0f7b5860e82fa334f3fa05fa0e13ca693caf41c2f342d796e8384de85a2c18961e8b052582aac11b60b39069c82564e08172838f838ecdc3cf6169716005f20e47625f9cae41c5b2414660b0704738dd042cba1e5d0f9e5e20e3d16178b06ad82cec17b651b50af15820e179a0b51051087832be070801066c878e4de421f411bc059c0e180276990ade5ec0e137a168b062587a2c14960aab0aed8236c7c4e0b38ae81ceed4796a4502a681c3004119232d106448bea28a073ec518e296a92b2070ab13481c598412814903ab2283002e20717bb0b339780ac20716c90b5e85ba4732d5e03861e97e22dc071fc317e35380e192e5202bb01d2ff49dfa2c010f8b8325c3b76087b04938279cd5f952039600963f2c4071de32201830caf8073f410b5e5700e2d4e1ea70edd85eec2ece08971a9b5100e655209bd0af18778c17462fb4b801c5a94a3b950038fbc82e52c0070d5b0bad8236c3d16178b05258572c14560c4b327a51ff6164e4ae8bdfeccae411cd5bfd8b6488d9c95314bfd8556973a4b1fa4efd043d82c9cd5f95dfd8519820cc3fa61d9310ac557f63f6669fd28a882ff2f3fb0cdd059a87db2d3fb0a33044585c2c3f6551fd85a697bf4194e2ea9160057bf63d7a2ba105a653bf63f7637c9043d82c1c192e7d791fb056bf6194a7e44b57ec30042b7a0d0d048685cd43e6a5e3905fe573f62d921fbb1be4821ec127a0b0726ee99184155158fd85838239c192e79e51fb0543f63e2e16970edd879ec2ece1f0719d453df63fa2617d05b090df4fa7a23b1041587a2c2c367c9d0f6f958f42fe9437d848287ebc2d467b3d0ef18576c17b61e8b0bc5820ac123623b10ffa82e3c3c221edeb0bedecf4fcf9417d865698b02fcfb627d3e9e88ec41032082b0f4585d2c193615db0ef185a8c195a1f9112a79b752c4fb09050fd785a8c3bc615db0f45820ac476270bcb23ec2b243ffe433d399e9a6f41a1631c5059d87a2c2c360c9b0b2d824143f5e16a32f1285e341aba1da9046e832b43d7a76dd0bb387b7c3b76763d04e18241c183a65bd376082e3acb7b0b610ffa87b7c166276dcb4dec2b24120a1faf0b519ecf43bc663910aed8776c17b617db0f4885e443d160d8b0bc58212c10560a9b048d87fac2c525e2505f283574195a3f61043d87eec917a0b61241e87fd43dbd48bda85e9c2f6ed520b8ea85ec2c94b47a0b9517e48259413721ebd18678339c2ea20a7b33225ecf613861edf0f5694372967b2367206e5ccf6103a763d0b8e87b7a867b493d3e9ec2e3c173a6d3da9969daa29a7b0c330f4d8266c3d160d8b0aed85cecefb9693d866c87b12927b683d0f6f938f4638a0b3b0f458586c3bc22666a71ed58f4ec7b09c3324e558f6183a15df391e8328cb47b1de104e1883244ccd723d861990d0416c209c313338586c12361e8b0bc582cec17b649eca21ec28cc11ce0c97172b5a0f63d5a703ca41ed51a41801703da01e8953c2e3a20c0a01ec300414221fe104a085c74f3b977dd8af191f043bc567dd8fae835ca8fbb0ca305ae83632b7bb087b39125af76a94246a13f225cf7618ea0c3d0b5e90f762ece1dbb0f9385a9cb6014ddd954a828caebbb08e71ed49c772cbbb7ba93192517763ea61fb2bceec7eec6f92087b0f1e9c776898a2610a8eecdf1c86b161dd8bb38239c3b76087b04838281cc5e976dd91b39da5498d20905257487ebc10f65e2506ae8fd82a5bb0ac90552822942d4a16ef0f0f82e3c16920d490b388f82289bb08010564820c4186209910ac88ad9aa1bb236726349037695d27f5d843d97d76160e7cf4b7aec2004ccba475d2dae82ddcf2b9475d840085e5cf2b95b5d840082b248aba1eb104d8856c43b620bb105db833dc3c1e170f16178767488f1455d84009e57692ba377730ce834e292bb080104de9597416721f21054082304168216d939ce99bd2acbb0a39113a599762d920a330b2e879743c6e17f70407834bc107e1f7f0b7f97e742b3a0a4f044c85a94197a17670473876ec10f615bb0b7382c9c1a2e61e90f969fea2bf3b4ba925ce834e29f3b08a50b528235cee8a0856a3cec22942d4a161f3ba28763a973b5c9d059c5ce76137a16d90531896043cf97d9d8f569f6a4c1422399204a894bcd2820cd9043d88c7c2d9e0bfb068b8d13c495d619d8fa09067615020b213b4e57a7697025a21068b53a763d5a5e00bb4ec2fe413f224210b2c85ce2f53b178f04a782d3c151e15b7064c90a72c53b1e593d3450a763d5a7694be4ec7ab481295c9d84008352416921ea10b6082a02c93b080104de833d4f7da0b61238e826542b2a31c5059d87a2c1556161b2b8e8bcbc88d9571d840097e141379471d840085b24137a741d223682a642d321e9904cc8595c2f6e09cf05e7878bc115e1eaf0b0287784191e0c99290e82894192a1e2506928badc159e08cf0ba78a79c15160b9d1d8085d948552087b058387f1ceb09521d8f1c87aac2f160bdb0ef185a8c53ce7940ba0ec2004137a0c330b6a87b5417ea16050b0d8246c3d16178b059d82f6cd3da1de2b7f6c7ffc181e0b2f061f8979c2c0a6fb4bdf6c2004137a71ed0b6a87b54133e0bdf06068586c12361e8b0bc582cec17b631c50b02830cc74d269ed8651927b644820ab2b8f6c2004137a50ed0b4c87a643d9e162f317653bb673a215cabb76c5a94154a08a506478233c159e1605049c9cbb6155622770b5558bb6b9da159519d08c712b9db0c330b02824e415561eab0f4585e2c16760bdb0ef18328cfd8a0ab2a876c7ffc88da0c0f0f2f879fcd6da0c3506068586c3d160b3b18e285814c0f16b6da6b6858149cda4db50f4583034cada15db38c8969b29adb090b068585654d419656d84de83034101a7075333682234161a1e8b0f8d8576c2f16))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17670f8385af4e3061ebca439c5b24173a42a934a088e6463025da9043d82ba43f7661a8abd9c5b242bf60b0715075eece186e0d2d22365aece11ce4d82a5d9c2aec1ae573b3a70193bf4e5065c033111821ec2ece1f6706738789c1a2e1dbb0bdd829ec102e1f170acb8321c3fce1dfb23595face17263c18af59c5b4ca98a6b18a759c300418c22090ab59c5a943e9166b3a3a99888a8d6767333c999e2cab5670ba106585aace2fa617d931325cace2b7a0a3d0fa9857b43fa61e4326105b2ce3de21e68a659dad94fd4174b3869c82ce46a4216d930695e2ce146609310b189bcccbdfa1edd3ebc87ecc5a625f338fa993082de670c010ade87f04b09209b4b399c3374c6466b3305289a4cad6674b813c9998c8c14a20c010b6487cc43ba209d105548250413ba1e690b10947f2f26724a114e889d82d2670c0125c098c8c3f820bc12f7e8c724494229d0b719c33943cf14e33866e9d0caec670ac90b458262c3d160d8b0b6582aac13960d39059c8d48419b216d90684932c43d920cf0ba19c30042d9215bd05b19208c14a216b505e097bf41962094d18e49c3d411061dd10ae687734cc4a25770ad182aa42f2a6990b5e9c5ac47f5269c2b9e9c7744127a1fccb1e9c2d34110629d0bee9c2004159209b10ad8876c417621e0f0b8799ae2f3a70bd121c95674ed9ea51d305e38fc04d6c951d3b67a82f1c3f8e7af5041357b4e180215bd0eea85f5459a956d3a8c999b4e1a5a5eb4a369c20041ab608db0f458292c15560c4b15e858b4ed9a609bd062589fc453696cd384de85a2c18961e8b05258576c127608db04e98574c66ee080315b85834e100209bd052c8596477016f53af5a834b42fad77538b188774413a222e6a3a9c5b2417a243933aa9876ec120e16a70f8b8565ceb260abd049e899c4c8857553860085b243df60ca70f4b832c414a21e5104a89864c10c21fa135298225c152e16970bdd829ec3cf61e47062387c1ccd856a538b64856f414667793055e878f4127a1fb305548341c160e17070bdd821ec14f61e4704f38311c3e721ff90bfc827343cc6179505fe8e0c4c5857793851985cf43dba0a4d0fd987f343c2a09630ad3820143cf60946a1c9c339cb5860a7b0528877ec196175938b64828cc2e7a5782a2c9c33646c597993861982e543cca0d650b9c8d65aa3270d2d35165864e68d20c00a0c9c30e42f897e938600856f4d62645130f2082e643f321fb70ee782abc2b5e17810b7e8567415160a3305b19628c145e6759043d87fec3cce73dd0ee882f44187a0c751f2785d9c3b761f270b538205c2e1a17cd06b187d4c18161fed06c48229469a96b13860085b2419220a910b48822a4116e1eb73a89831d4f02575138faa8b00485ea0cb0a289c56f414667e130f118248ce2270a8b2889c30f49b060c7527ba5f84e180215bd34098775417aa17d50b7b82e7c117e1f81054585674b1461ddf33ac9084e10f61ffb0f339b04e187a5e030ef69e04c2da61dd106c45e04e187a7b8126c15a04ea0264012a409c30f418ea1deca809d628cc0270c752aba5004e10021fff2bb187d5412aa09052fd19478c3ede76630b5182e4414b20b391d3382aac2d5623b10f458362c7a5243830b8d821ac15361e5b053887b04161a310115d45478e2b3a66e3241e931a42b761dbb2c5185d9c7c9e0c5eb371c5b248ffa087b0b7d857ec160e08e7064b87af42d7a74e306949b38e16a26d630f985d38e180216c90ade88d9c6f8e675914528250414d21f310b3087834121a79a30b8193d8e2dce35950ada55d8e1516159d05199898ce6c61db32b5197a72e6c70c0135d19628c18be516305589b58e180209d104a0856ec2cf61dbb0f3d8249c2ece15e72f419e68aa2c71efb0afd876ec10f615bb0b7382c9cb67176638f169bed4938a15db05ed87a2c2f164a63841582f2c3d567c82b131d20f42b761fbb0edd821ec178e17670f0b82c1cc0c67b25367a82a94114a0aef2d518587ac0c756a325c05018e907a710305dd57e8e3b2a31c5059d87cec3d16178b0ae582aac17165f9cb5d1cc6044a5e087b0fdd8789c164e09410ade9e60c2cea3ab9302482432cb471e2d24e25168e18ea1fccbcd1c5674a6d159a38ade828cca5460c130b0995a8c970209170bdd8219cf3fa58a30b3f55a8e154a08a5060f87a7cb54709710f2c9631447623d28a951d3bf4b9d244a336519628c145d6ca3b451831c412e2282904298333a8947483d3dd49d80ab1470d713451d1c8c814548a38f028a6dae1470d711d2491c8cbe4540a39dfa8d5d47f115f2384de8574c2e260b130f3e88f3c6091472386ad85d6c3d16178b0ae5828ac7f115323842982512c6470c010b6493a94128209d130919648c145a093d0f1e9eb141551592386008258410c236090f2887cc2c24715bd051982d8c1486522326105388e19ba169d20be8e104904664232d615688e187a3e4f0bba90f72e4470d2d3df65488e2fe60d62b111c5b243d7a3b373e015708e3fda0a2d0bf98350c1ac554238bb38f93ac8470c0104e88774412823c6934615208e180216c90ade82d8c19ba169d277e973a43d7a3b372e01825042ece0ce704e885e8410c21dbb053d8205c3bf60cb10f2882aa46c12093d0fca82454145a792505218358ad38716c90f5e8de242ece0ce70edd829ec120e1dfb055885ac42da22670b361c7ce4155216150bfc56b0e180217672161876ec2f423120b161c7a8c3c9942c38b6485d9c19ce1dbb053d8241c3bf60cb10f2882aa42c2a3608b461c5b242b761fbb0edd821ec3df60ca70bb382c1c15521e5104ee89ae4196215cd055e56d0e13567744b5a1c200415925a4305a4835243ce26e43323482a0466421e8b062587da415560beb0aed8292c172a0b39046d85ee412ca1659213285b8adc870801056487a8414120d390b148f0d415555a438400826f42b9617cb0f458212c2d160d5b04d582a0416720d390b2c901a2c88716c9051982f4419621efb0efd876ec14f609070b5387c5c2b2e0ce7061e82af4af07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2420ad2dc356c3eb608db0f458212c14960aab0fb585dac18963777059c833648b35645b866788b9c70aa685aac2dc5c249d35685bbba9824f42d7a1f67067385eec14f60afb0efd87cc43e1a0b50abcdc576c3bb60bdb0f458362c2f16168b04b58356c11d61eab193a9166c13ca0cd91bbb8296418b2214aa2cdc20042d9e220f274d85c24dd360c5906328dddc130a0ad927545ba6e581a0ccea74dc23245dd20bc4ab4dc2e24bf466c0b368d821542caa0955048287d3cde360b6125d485b843ec2168b05c587a2c2f161fab05f5828ac3e7623b12d34825a417ca0b95063288b9c199d6f1ba5f591b4c77ea68a31aba831c447626b4306a4828bcec6678f533ac8333c10f60cc70b225b46e8836252f0619828ccf0364ba904c582e2c18960d8b0bc58292c3e1a166b05d587cec11b66bcb0b718768c18c6612b055987d3c10e61fb30f1e85af42ece0ce70edd829ecb3ca1dfb0ee885ac42ca23c84a20dc2d84f0374beb1be891b4c2f160c75061e9360c17561e6b0f9d85d9c3b761f270b5387c34d796170d0b718768c2f994bebacd19fa4ae7d70ac934f587f2410520cf70b0782c3c3dee1ead3cf5826dc3c2276d4bcf5c2c942c0a7dd2b4f5c30042b7a5ccb3fb5857543baa0bd50bea82e043f0261c504ef9ebac84265f5cbd75c5b243c221e0d1d5c8249c1a4e0b270b9382554120a1dbb0bdd821ec14f609070f8b82bec2bf608e71fb08581c2d7a0cc904348a292fed777ab051282554f0d61ead2fe59edaaced70d5b0f559f5aaf6d760a11297821ec3f760b2727359b5aac6d70ca30b3296b82fad7674504de575ae114a098eb6b5c30042d920a3320be9fd04127a1e3d0fd985774155209070edd833ec3df616b105588e3bcc1054e6b86009af4ca39669c2b335c300494d615bcbd35c7af4b4d716bd056e894e294d70a752f345c9ae1a720b390f6c8276499617c6b8ec882ea2b8d70c010ade9e68cf7520a750b3a9ea641a19786b8bcf87afc197e7ac105b0858142d4a08a5055287e3c1a3e697304f75deaedd9616052dd5832fc6d9250dcadd5d72ac16c27cab0bcf87afccb5563ab86ad85d6c3d16178b0ae582aac14567c82aad5de74ccd6565ab8bbc87c3495960b89156497d74187a4d83043d85d9c11f609e70edd98c943e4e16a7040b9848c2e1a17cd05ba85dd4d6320911068f835048b257cab8f56931a2b95758ab3a55930ac2f3d74abbc55930acbf4676a90fc75e2ae98561ebeac55c30ccf582085504829bcac19661ebf1db49b02cad956f2bb515858b4b4564b3d2d9559cae2dc64ba90631984aab6570c330519831bced521f8f37e585a8c2dc61da30631984ac97523ec505599360c187a08730bb3876ec3e2e45dd12bb584ae2d160b8b1a4187a2c2f160b1505f2833e43f560a2b0f9d8b06ab4574b3d0bcf5a8ae8456179f05d795b2cdf962cd8a115ddaa498560c6f2e8187e3a98571ead259e5d0ae2bb60bdb0f4585e2c1ab61eab193a5a0ae10020b21045085b32a0576aa522b2580ae100208c105a083132bf97632d241e5bf2e2bb60bdb3be5c7a2c2f16168b06ad87aacb7974ba9193a5af2e137a0c330b518328c3e4617390559879f42db23f56a6e5c30cc2d4616e3063189084156640e90b2c82594151a1678a8e5c27742c9a0a5117689640c3c196ecb8592878941a4a7acaab65c7ab4a3ba4c693e655eb2e195a72cb263492b2ea65a1f8eb965df32ca3ba0d1f2a25827baf9974b3d0fc75732e3e7e15bf0f5694374144a09550b029432c16c23181043d87eecbe9550cb84529832ea516169ea065cc5dc90797f4b843d97d2e164e09e73dd499c0aee9709bd061987ffc19ea790b05f185f8c3fc608130b9987ccc196e16b7058787c3c135e0adf0f9f82bfc2ffe15ff064c9912c180a1f5504aa824142ede5c4b0f8e9092ca51643650b4f8207cbeba087b05d38799c1a2e7a8b04298fbd2c49716ad27015092e164a6d3d06a75712e16c21de106a782e74ed51544bbfae8ec02c897404b05129212c164a0b9d06a75212e15160b252825c353cc097532d22855012e2c0a0a8b268587c74f582628b21c555e2e2b7a16d3358c85f4c3fa61e43393885fb42e0a08530ad650e2e195a75dd043d82e9c3cce09e7068b94a2c2d3e7a8b3639971cc2ece1dbb040b99a2cc64a0c3d0b699f42cc24617d30ec9895dacd170c15050a96a2af51715ad2f5956a2e2d926c732e399eb147a21528b84f29b42ac5171f950b5282294154a0d4f0b4f8207c86ca176f06569022c911609e531855222e3e2a23b105628ddac1855408b860085b24181216090f049360c2ece0ce70edd829ec6c121dfb0f1485944b5663066b185c35249dda0ac4be85c5b4cd5666b18b685c336473e54d0b85b0877841a9e16a52285c32b490e5790b84de830cc3ffe6cf30be187f0c10460c230511822cc19660b370f9b8583c121e0caf0baf824fc2efe0bff05de87ef43dfe0c990b029102ab8175373059c5b02e2bb60bdb0f4585e2c2d164a62a205d3fcc112a0995069687b8c2bb60bdb0f4585e2c7f3a1eab048d97e829fe73b690aed8776c17b61e8b06c585e2c2d16082b043582a6c17961eab048d8979c159272f306b78241415165ef30f2788ec4164a0d4905a48fca42b521ea9069687e32bde70b8905ce85a94d5e60c0d2d7985c54146a3f9cad79d7e846fa16af38b1694cb4aa0172f3a1798df442e2a3f9ca179c296497060c95059c5b3ce3ffe6673049b8303c3cbe1e7f0b0298dcab1e709bd0b6c82b643cfa60d312648356a81e708010564826f4186631b7154782acc16d20ad1057c85a842dc6522d17da5cdce16823a00a9b9d8a741a716373b9118979c1a5a6fb4aeb9c79a476ea1f16a6b9c2c942c9d7573b4fe83352aae71fff045282a94113e0bef34b9d6314dd0623b13001985ceee8a09ab042585f2cc9e96e738b6482c643c320aa8ab39c21cc15656673bdd995b4a8ce70c010b6482f44779e0cb13d62877041552094104309cf4ab8e73b4f05195b1ce2d921f170b4b876ec3cf6) (ReplayFast.packedGroup 6 0xa2b05d587c6c4762080123698d48419b258f3056085b043cb209c130b2831bc2e720a4904f785d9482ce1763059682b24120a22b9066a87b943c5a6382a0b3c30cc73d216e3053185be4161a708705ca5999e137a17fd35d382ce41a722d6905018780c2cb246d31aba88ec41866508737e595a943d1616e30bc585d2c17d60c9b06318298c3df216f905d5879ac3e361f3b055982c34f3260b9504b982cb45b916ba78400830cc155616ab0f55826ac3d160d8b0bc58212c2d161f4b0415876ac14d60d5b059d821ac15b616bb0bf582f6c2f9623b1059692c9c1a3e08a5365382b6415020d590f9185b8c18c616f9055982e54126a167304815b29ea94e172304518e33aa94f0c330b718768c18c60a630559821cc9bba3dd5043d89d841226678726e5831bc2e7221e704828ef9c15a2252f04b488a3a964f0c33066c82794172a752705598c6dc18c638710b715d49e6e02096515d35949e9f8e0cbf0f5f9d09cf6064e27209382aac4c621eaaa093c20041a722d69056c82a029c4f09bd06199351c3cfa0d3906ad85d6c3d16178b05f58576c14561de30af188ec44a9216f93fdd5d09e137a1dbd3463826f417060d39055587aac3d16178b04158356c17b623b113ab909929f8f09bd06199971c3f860c2305de87ef476d24d470eed82f6c16720d8b0bc582a6cdb8f08011be8827041582178cb2e3c2b2418667747059c834e4bd8e085d052e85b64838f7b033a639b3eabd8f09bd24639ec0cd18e74c70f3e8356c16b61e8b06c58586c143642c72e6387fd2858f080104e091b4ab98f08010ad08298c10e974c78400826f414061e0306ac8f7d4b47968c7b7e58578a918f080104de82e0c108615d937a09ed043fea09c105405dd1e15561eab0f4585e2c1ab60b3b05ed882848d4a7ac0a9a3c2554f58163478b459bd044e4e1e8b05c18be229a8f09bd055587aac3d16178b06ad82f6c76d21e7ca4a3c56fc3bc20a8b2fae9eb0410f6085504aa9391e1a2e666530655591e14920b850b048299456815a478ade8214c2eca724793b087c0cfe8962478f6c8782493817c47b979835bab88f08010552822942fde629d064f5911e3e5a7046a223ddd14975208ef3423c2ce4bd0e0d38b823df9ecb9fa087b2023c2c9c13ce5c6aafc3d828410f61fbb2a835de1e2d823d68abc3dc01c186567878564830cc162a0be50bf2858a4cfba0ab2a9c3ceb9cb6f56387a622982845802087b2e7e82c9cdad57587a61a9661aab0f1de3112087c8c19465788acc3c7cb4d30f410718bb99d6410f60b2704f387c348ff55e8784009c1a413794e878f4585e2c14d60d5b0f559f41af50f0801193a8298cd796682b301582a02c50f0c590632878e4a0063cb6b643c2aac3d561e8b0bc5876ac14d60d5b059d82f6cd79635e6b843c25cc109950878b458356cb79540879bbb834e4975208490b458262c3f161e8b06c58212c17d61eeb0bb582e54b7526307864283412860f0b272e835f41ebe067d6aae83c300418ea73dd19348aa22aa0f0b2712979b5aa8a0f0b55160087c5c192e16970edd821ec3cf67a2ca083cc5dc2b7a0c3d0b5e85d9c11ce1dbb043d8769c14ce16e7059393fea940f0a8b3ddd5c81e2f52263ea903d07ec840d62078edd833ea840f6fb52c0387654638a0b3b065d87a2c14960ccb0b1591372b00f0c333f7d8c7a4e00f082b0b15979143d160a4b0aed832ecbd014ffb8ad69780cce0616432c1051fee2b7a6c732e3985d9c3b761f270b5385c34ce060c75061e96084148617ccbafdc5c24182a0bc4b2fdc7d944c2945fb859d87cec3d16178b055582e2cf6f551fb8f9d85e2cad4941fbb7da8eb9afdf70c3337da9abec3d160ccb0aed913743bc6162b2f228bd5ad5f7082b059d97eeae5f709e7068b95d62c5f7087b217dc2c1c11ce0c973ac15b3ee137a75a50f3e5d3ee3f8e08e71fb085af42d920a3338ee8984414163836a87dc21ec1a2e08330fe987e4c17263dd4a7bdc20ac14561e8b0bc582aacf6f7175b3eb556dee63d244dcb5bdc572c3f96380f0f458292c1a7615d31dfb893dadaf70ac904de82d241a921e710504858a410561e8b049d8f52413a61e7d04c18d6c2fcf716c905838239cd6494e7b8400826f46fa20a810bc585a2c13161f8b3b19877ac2fd61e8b06c58212cd6861e710b65822ac15560b9b04e58766c1672576504d682d6416ca16030f018f0a2ff771e7305ca57eee186644dd2c5a8b8d2ef770d0d333582432cf7758c53741985caf7770c010ade87f44ee9673eb0f2087664173217990fcc82edc2b9e092f0657826bc1b021781041787ab485760a2520dd82c94151d41bb85c4878443c4a0d250b678333ca8c25381255d821542caa585b374d52aeefb52252f11cc8bd64d28142bb8b0295a6c151e1e11201d9f6a4c142252f043d82fec198e0d170bbc85a9447326941118f83024a276080904429f4ece2760b5b0fad8362c10961eeb0bb583414151216cf04f2899a2fa7716c9051987d3c5f5e0cd537408f15c3c8a0979055482dcc5b523316b89dd88ecbc75513b8b648f63c6cee0ce90558578ee199e763b17ac85b3aec7709e5066c8bc8c3d160aab0aed8dddc2cb224211b14548ee11ca27aab11dc2004112a31c5059d85cec3e7608bb1f629f6743d160d8b0bc58212c1556166b05c585eac93b5403b8400821542caa0955048287d3caf3651db044a8c7141676173b0f9d822ec7d8a1e8b06c585e2c10960aab0fb5859ac17160b6b0bad85eac8b360cd924edcdddce3b70a5920ce5476e100209bd322d8316418ca5a5b2a5291d6c2d9e585b2e6d87a2c1a960aab0fd58dddc16720ad90b6c9bd6c17c15cdb8400826f42d16096b110793d6c11d60ceb06c585e2c2d560c6b1bbb82ce415b216d905409bd6ee6e61e7ca7adc261418e20cc9178689c5a8eb709bd04f2833646eee0aab0b5587aac3d160d8b0bc587d2c14d609db059d826ec10d60adb0bf582e54ecb60a630b719bc842bf208a31b5487d343cfa1e5305f95d96e81e616a326e585b8c1926))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4b06ad82a6cae9e1fb50ed0832b4c65a3e4f3d6085d4412820ce70ee08b6daf19f0b2523699953c8e9e1e8b0555834e4ae9e1e8304ec85c7cbeba087b358c55d3e137a3d810f3e51d3e1002168b0b7582a04beba087b1ec0826f43cfa1e83358c930842e3e0a530f049fa0aca9f0801064d82a6c2d361e8b06c585e2c2d161dcb0b5587b2c15027bc9059c834e42bb20cf120e387a843b2a0a48b527c35043dc209c3333982074183a0bbf3ec782894154a08a50af785c7c12e21e5937419c9ac8f8a0aab0b55856ac3d160d8b05258356c11d60a9b061d82c6c137a0a351ec087fd43d261e7d0fc28360c2d2a15e2bec7d163c1ab61e8b05558326c164a7ea5059c5163e164a09bd2947879f43d067f5d060087eec1a2e4c2104a087d4c195a09d11f2796a2cb4467ac50bb385a249c461dbb3dbb54a3e5ad216ab06c582a6c7b015c8fa87d9720c9c054c8f8b6485bc413e20aa9252b824f4182a4a40b447c5c9c2b6a0d0cb847c5b242c320d1905545023e17d61feb0f458212c1ab60b3b0bed9880ace1f0c010686824342c4257c0b587c790c2fd94b0faf30994c4c4c26524b187c76b4ba1e7d0f84e19e5daba1f16c905199afdc3d4a17a50fd28219416ee09cf0b2f85d7c3ebe0adf054585a94f81e0b6104e19ad942b761dbb0fa382f1c19aa09050bd78f2d48a060d250577877c4a6457c0f84e19903c15de0d2537da8979cf01d640f8ef88214c8e21780f84de9f45c638a0b3b0f9d917ec3d16178b0b0f82aac2eb60b39069c9ef24918e0aef0f3e85ff4b8f16bf7b7bb9a7dc8a0e79f6a9fbd27e43d2678a8a1fbc26f4dc060c32aefbc201c3c0e1dbb0f3d85b9c3e2e171720925e7de2d4a0cad38225a7deadee2c013eca8325aa3ef09bd061985f8c137a0c3304098207c86ca176eab7bdb3dc14666b650add87eec62ee1dbb043d834c4110e0b07064b945dc3f656cf7851e9ad9417761fbb18bb85eec10f61e310f438ec842d920b0704739c5da81ef15bd0bc99a12419d96f778be1822bc16be0b7f0bff87b4cb6ed7b77842a8d822b6ef09c30fff9a8b43c3a085b062d87a2c2f160b3b05ed8c714ab0d75778edd85d9ccaef0cad26c1515de138609debcbbc2b2414520b37065b97ad2e2ef3669065e545de2d920a330b5982b74887a163d055485b94d96556778600856f414660b630bd082184b8454a778ee082442e4ef0d2d2e8b9f45ac4ef175b193a509de98ee17d30b1e9b0841a2d4c778b6485f4c3c2e0d170edd821ec120e1f17047382aa4eb061ebd0b6e831faff6f15bd051982f8c18260a130b098784c156e170f0f578337c2e7e0cff05ff82df419fa1eb32f5b876fc15167ac1060282554120a1f6f04e1986dc169e0b2506969740ac36f755725c0506de7d4225e7398b57aded5ae4037335b8249c3b766036b35bc5b24f46e6f370f14992dcabae085504aa87814d96e1dbb0f0b92e02d96f17fb0bc385b1c83260d88b25bc30042d0257d72f9b8aa04463e087b0fdd8789c18ce56d73ceb57cde12aa4b80b79bc5b24866e0ce90b7485af411ce0ce7043d829ec1a2e1dfb0558825542fa54337860085b24155209070583876ec10f60cfb0f7d8259c2ece1fbb0b5e87af4ac6e168104b0831849d661e0d0f9882414bfad56378600825043dda46d6bd1bc5b243eaa60370edd87bec144e1fa70bb382ac42d620ce9321b82aa4e2060d06b21bc5b2414d208510f2885ea4117a56d70ada8ac5ac06f0a672f01500deebae1f5537eb57f5e2c9a0b50b7ebc30f42d7a206105f655f5e18021e17048b8345c3b7617bb043d856ec2c4e08e704a087af42cea16dd04ee97842ebaf0a8b2aebcaa0410f61e672f015e75e1802094120eb82ac42d6216610f289784283af1dfb053d8339c3d7a09dd0ada8a722adaf16dd3e2059b5e3e860bd2a36bcc9a43c1a1f3505ee5ab5e2d4a5d570faa91d5ca1ae0cc9346b9735e2d9215bb0fdd876ec10f61efb058382ac4e40e16b0b46bcf35c3df61dbb28145435e2d9208070503876ec10f615fb055885ac49d660ce916cc51d5e119208070503876ec10f615bb2bd954d5e18020d0d048682884d2055d57baab85f4adaaf15bb12d09840aeaaf16c9068b85c5ca702087b0f3d8239c3c0e7280b8abc201c3b7615bb3f2b5055e4bce3274bf2bc201c2c0e1dbb053d85b9c2e4e7ba93bdd5195e180216c905788208440a14a57860085b242b7609073adc5095e10020ac936cb826c43b621fc904148583c161e1ef705459460c90af50572a8b8dad2a0af5f5d043d99e5c183a15f73d6082554cdf25c39279259e5eaa2e09b6a3cbc26f417060d39055587aac3d16178b06ad82cec17b664b50ef15b65e15920c33348b9f25c134a15a506af8237c2b920bc90bcf96a5c3fa27a970f4585a2c1ab6569704258a9d2ad2f1fff0f9587fac53d17a978fff98a5ab52f1fff12f3857842d161e8b314bc5cac17d629e8be4bdb25cb62e0d4eb64bc26f418664d17238b87f0c18460bbd0fde8eda49a8e15db0eed82f6c3d160d8b0bc585a2c153625e7059c834b4db8d4717b58b8313cb62f0a8b27565ac5e1a5a6316a58bc76b43c397317865c9aa94fdc963179f508979cfa2f742b2ac35745ec68e09bcb68bdd0ac68e14d178fc79bb54aa2f53473b545945e14c615e30aed93a1c17b56917a4a397f9c97521de10b458262c17160c4b065f87afc2f3e1e8b06c585e2c149615db0b3582eac3e7608db05458eed42c5a0c3305199af2c2dc60c630559984ac10e60c6f0482894bc83a9701784f283364172a1e6506328b71abfcf1ed3054592f9c1abe179f069696f9c4dce7ac0adf3c5a8ca0561de2a5f3c26f4186665270b169079c3f860a2305de87ef476d24d470aed8776c17b61e8b06c585e2cf582086b30f3c2414f88d41e7869692b9afdcf0c012bc587a241312094105289af4c10aa16551bdb8221445cd4ae784de832fcb9ce1dbd2173c5b64d90e0d38ae73c26f4ccce4d470f3e82ce41a720d5b05ad85d6c3d160d8b0bc58572c17d60c9b0aed8232c2cd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6f0bb7879f2cfff080104de87ffc153216990f4c826642b320c570b2b876dc2f6e09cf05e7878bc165e1f2f045785abc3d5e0a8b04e1858149dfe099518e282cec3d160aab2b8e53bfe19326aff317f894dc192a0d2d175b8a79ad5ff0a250b529dbb43bc20c8eb17fc34b4f1fe571d055587aac3d16178b05ed8778c194631b6bc7fc2c943c4a0d25064782b3c119e0b9d054485b4cacfe427f050a9ad9485524b44b3bfc2d1c138e0ba70f338345c8a5d4b7f86589cdfe14661efb0efd876ec14f61f1706739e9aa9aff0b070fe38325ce11e7572a2bfc7894113d797fbba582074fd7d697f8f8b8325c2d2e1dbb043d879ec100e1fbb0f83942fa9cff16d30544909faacff15bd0b6982a2484fe6b65046492c3c100e47a104a1909e284ff15bd0add82eecc7421dbb0bdd825f4100e1e170f639e5bc3e920c4539385c1fe48424d472c798310a80ff0c3305ca85f9415660aa30b718e9ec484167bf9d5088ec41866742b23f78778c2bc622410fd1936fc54821e7326a38e0a29b7f0c330559947ecaf1165bf8f8b8325c2d2e1dbb043d879ec100e1fbb0f839ad949da97ebf8696936d4df6a5787366f9fcfcce7e08d534fe87c5c192e16970edd821ec3cf608070fdd87c1ca17e4cb30fff8593c45627d16a25fdfabcd5be5ec51333830d48f2e4d46a85fc7ffc9ae66b6538cf5fcfe3ffe0a250b529bfb42c9e23b13c6f59cfe3ffe6b3f0f8c9937c2c9d6b3f8fff9a0fc120a675f37f6825bc164a47852ac385a8c3c3a0af50aed8776c3d160d8b0b8d828ec2c960a9b056d85aec8c7e0b0d2a1285e34175a0b912074906328c7f0c950592820043ffe1e1d041a9bfb43c4a47852f6682ed42f6a1f23251682d4c15026e9106ac87644a5dd683f856485b2418661fff0ba69937c2c9e1e1d041a9bfb4fa2e1e2506928227c17de16d32ac38576c3bb61e8b06c5876ac14d6171b06ad82cec15360b0d35e591f74a84a178d0559835742eba1e910579858a4ca8a09690554999243eca16f135b2879a476ea15baad6fd1e14d5bf66c504de8778c2bc61f2306c18fc849a8e2d0cb66fc26f41866085b3c418316ac9bf22b105929f45af1bf1fff05528229417de089f23e29c9acbd8a1de305558328c3e461e8b06ad90992cebf1fff0482906dc12dd5b5f8f86831d4dabe15bb0b3d876ec3cf609270af394da2dabf645f3ac39f95c8abe095538af5157ea0be6d9f048687bec92bf6fc13dd45c57e18660a330fff87d54120a47fd04b7821ec2d460b0704538269c192e4cb30b868593cdf9616e30ed18318c2f9a612b059e92ea43f663ec52b395917e1aaa5b9ea22fc2ac42d624f9f29ab82c1c43aa7ba8a82fc249c164e1dbb043d8241c2bf64f9f860085b24156216b10ee88274453315b9f846a91ff410f60b07373954e7e165a5206b1cfc56f4f75269fd27d495282db3f0c01055885ac43ba209d116cc825043b760a2110345267ec2564ba8b8cfc30042d921fff384796bf411920cc905f785894c43d569f98e287cec8bf67a9f8bc582e2c97516a9f84b8859c4150216290f6c857946dce0a8505ca5b27e10021fff37419c9acaae616ab0f55826ac1b16178b0425823ac2fd617cb052d8587416e20a490f048582415024fef1a605ec7e6f6a0cc306ad82d6c2eb608db0f458362c2f160a4b0ae582aac17d61eeb051587cec189623b118e292ea4ac3e0a490f0485824996234c1370fc58e414ca1f4505ca5587e10020ac904b8859c4150216290f6c8b99c2d0a1638b10fde184113d421f860087f142f8a1e61061c5307e3b865151048693544162d441f849385c9c3b760a7b0b7382c5cca49501f8be5829243c1216090540858a49fdf1e59053282e54168a0984a3f7c2facef9617eaadf7c56ecfd8208c906649b55c3eaa5cd6a1f7c22f411aa1f3caef7c30f418ea08bd3dfe87832abdf0b270b93821ec14f615fb0b0393acc119171ef850e9adecc5a6080125d498eace1460a8136bd820642fd223b13721820ac73e21e8b14585cbbe187a45a2a977c5dc42b8162ef86198586c74b2091aae77c2e4415016cef8519857dc2b5a0c1d3959826dc3f66452f35b2821ccda5e1e773b589215c121608950b4a8c714fe52173b04898362c2fa61eeb31375adbe1386179ea5b7cded41ab6175b046d87a2c2f160a4b0665828ac18965386aab7df43c2fad656fb23e876549ef9796f84199c6c482dd696f859d87cec3d16178b0555989da82df15bd05b182ff44d1e0bc2a737c270c2b7d766f844a975c46389666f860085b242f620cc90adb5a9bee44a40f705fe8334cd61d626f852982b1284df175f36575f1be10020aab0b55826ac3d160d8b042585a2c105616eb047585f2c47625647312395b1280df5c0b04005febe18020a33333285b4caf1609890bca828542fa609410ec98214c5b521fb328fb85b742ca217f12eb95b6bedd06726b055585aac3d160d8b0b75823ac187653f704b887e2415021ed904625fabe10020b39069c9ed14fad648c70f6c919141ab60b5b054087a2c1b1609c10b0d8286c3fea65a3043a5b2be137a0c7d0f5f8793c87ee4a070592830742bb60bdb043f87a2c2f1672250b4587aac16720d393d978327ca65e4d6506b75ecbe1802578b04c4825041a8237d0a997c2004193e5a470f6c8d33c2fdd6d2f8ade82e4c11ca7246aa97c56f419a64050a297c2a24af15792fa87e85b22b25f0ac9061987ffc3f3a085d052e830dc2c6e1ff704978597c17be1fdf0f3f835fc16fe08ff067f877242c66402f3a17832fa845f0ba12b3b5f0be193240caae17c7eec6066087b2e415d0be2e3a682eaa17c3264940d642f864c8c5dc85f6483d3fa55a0be1932482f8f569032ceb0d502fbdd499492c05f0c993ac3500be19ea6bcf062782264173a7bcf16008325cfb2a6ed4bde7c5a94da795bcfb5b2921cad79f0b89064c834b42c0a1ed305459a93c3bc2080106008270ccce6081d060e82efcf19e0a2504aa82a94114a15ef0b8f9c9acdd060aab0b5582a043d160d8b069087b643c12) (ReplayFast.packedGroup 6 0x163f0500ba8042c0a7c9d0f6f834b4caddbfa1f50082a643d9e0bcf4e80b88039f43160547d0c30042b7a92816750857543baa0bd50bea8575c19ee093f05c087e042efa0afd41d0858b4e9f6087b0ffd8799c1a5a09df72009b04b0743fea12503b96841712b5a176d0c32b4beba087b06338799dd001b5a184ef87cb4842674faf2d0c5e3df34209df0f969ebabf3430cf55cd0fa804df6a25e750d085b4c123e1e2522fd8c714d9be4db5368b96b7b43439aa10edd8299cbda5fea18fa1832b4e9f6087b0593858348aedcea18600856f5c7821d9905cc87e6414ae0bb70657836043efa16fd0656bca8335430b630ef38785cae21caa184e187ab4105df2a1ba7d821ec140e0cc704e38345d3942ffc0c150c7c5cf25e1dbb0b6e89f3b3943ea010592a1284638a0b3b0f9d87a2c2f160aab05c585d6d894337b52de5612871442c8a140906e2862b9617cb0f458212c2d165b42e450e74842d9e9721705087d0d214316d30fe97828618660a3375009bf2dae42fb210fd9a9c8410e656a50f9185e2c2dc61f3b125875c86bb061f16cb90c234c142a17c4d390c26f5d40242e70f3e7ec8614660d5b236987a2c155674b3059c87d3c3cb20ccf0bb28d3d4fd661e44d190fa804152a23b1040c94f146f6a3574ce90fa80419b237134a9082a544762081974a0963132a43ea017490834e48bf6c90137e582aac3d161dab25937a4863e8637b50fe98356c3eb60a530f458212c15560beb0bb5b7f030243ea01592087d0c6f6a1fd306ad82d6c2eb61f5b052987a2c1b16178b042582aac17d61eeb051585dac4762aa20cd10c5bb42b6a160cd510f7f042da616cec510c2d849752168b04c582e2c1896252f0f458362c2f160a4b0aed859ac17561f3b046d8ded42d920c330519ba8043e1a6bcb0b718768c18c60ab33095821cc3e9e1fb30f1e85af42ece0ce70edd829ec120e59e50efd87744782dffc18547a3f05cf81dfc1866c82794198a1639318382e531f831e11046483324463e513b610079f06105eea0104e18bf641a5a9bc1106ca4f03378316c90f12834942d9e0ccf3afd82aa42de265fac9e0fa8050c81e3c1d620a85042c5a74fb043d87eec11f60a0705a38271c174e1e6704f38345d538299c16ce087e3cd6ca08c9066488c7d4401d9c185c4b27033383435964e09ea7353837c9d0beb72707e3827ba954a07c707d4021ef70f5f82c951d820b6125d482e2c1896178b052587cec11b631c51bdaa68031d83ea014d60b8b044762082b051587a2c2f160aab05c585d6c6f6a3274cd60fa80419c631c5059d87cec3d16178b055582e2cc4ede2c1c160894bd74829a00c160c2b242d9215bd0619828cdd4021f0d31929360c187a1f430bb387d9c19ce1dbb0bdd829ec120e1f870f9385a9c3e2e164704cb877ec2e1afb410ad697acce566552f068f87ecc98420bfd6480917ecb18a087336979b89449420ab304f78cf3c3bca0aa905ca825a4576dfb41860085b25d4021dad4300919cd93020ba105188774411720d1f04a082aa48fde70170be09b8cc18dddd41f5008933b3a8308010564826f41866ea0105ca82f942fca67870b1482acc3ffa17910fae8c4041752778706267a506a78a37b4d4a0dd3ec46ce8941843d8279c1a2e72fb728090283c2836917250368506f93a17d70f7b87afd1c820cad3a7d821ec3f766b657a00639063f1e0b25492082d854c8275770f8b69907d402fa414320d745d3301fa41bfaeae90613ce0d17792066907d40215e30ef187c8c19464264f920c7d0cca49b241f5009745ccf7d9241ee2087d0c988a0cad3a7d821ec13ce5524ee20fa804df6a4ba94cc06b10619ea0d2d49c0a2e04fa1e84410afbb4e04136e0c1d59406110770820b613d606e107a702e8415940661062d5a5c8ef420c270c195a74fb043d82e9c3cce15ad7500a3e04183a0b252e8bba8042e9a5eb3058f917ec638a4db5225f63e07d4026fb57500b6e042e9a5eb304c79b37c9b6a47850f129ab7bb703ea0104caaa603d70399810f1297acc131d8b81859b8583d4702d38184e19812b2703bd015ac09eb0347031e4f04e187784195a31773a7d821ec168e09c705d38799c1a2e426edac0d55bc195a74fb043d87eec11f60c6704f38345dc302b280ccc0fa804fa2ea981b4b78c713930315bd0b699ac64af161e894980931dbc3036c732e399bffc2ece1f670673876ec2f760a7b048387c9c2d4e0817064382a9c3fce1dfb794085c348ce66123061ea18042f9a1dd105ba97cccb5158a818bad96f2be50379d327196ca0613864a06e940c3375220192818564830cc134a15a50ed28335c1aee15cf0acf8357c3c669d010bcfa220416c2a4810afa827d4940da481c240af40475698481842faa2042b1e0c1d1158886d4940da881ee80877d48a158881c0408217dba020c1d0ac7832b462ee6b6f2de7602063b5a0d2d5e808563c14666b6f250382c94195a74fb043d8345ce44a8b01050fb2c0419de08533697909dc3ea61fb33d629e4bb96036daf040062c062b7a69650b699c6c5260309430ec98214c6f6e2da9050a9eb137a030b892fff77406d6de4a06ce80c7cb4e9f62367043d8279c1a2e72fb20509eea5ca0315bd32928334c3e2e0bfd0edd85a0c2ece160d0b7685af392030beb0bf587a2c2f16168b33b564406180216c92ad5830f41172b60104a0877042f82d60106589b8cc6c018e0186b985e2c3d75b601a11783003ac030c010ade82f043f8263d31b446180618024b7f2d11929dbb403ea0165006680684ae4a06f500c2fdc2c5e592ee500c2cb496de539ef900c201c92be5df6e900d94c4f7524b0ef100d9ffc3f9da201b8d4976a384031ead305099c84d2822399043d87c24463e0bfb291d82023e8034b0f065687d0c90e5940186569e04bc80309df30e29ebab88030a891d4f6100684ae7bbafc00c58acaf0e0a4b065d8c713d0030a33060e8777cc1eaa0010f5e87db42ece1d9313a26800614660add0b6e9e4bc3f655fff8f4e98c3adfff081d329253ffe137a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fcb3395a24c3d2631f430b069fd74164d89318619ba804df9647ef1f629d2cc2dc60aab0b558318c3d160d8b05598356c10d60965203f638c7d4020955045282a946d72091f0f7782d8551c2b5111bdaa4344cf759a31f500b4c43d4632c010f96973f394630b0b7118628c62d920a330b2e8797487dd92318696ac903c463ea010f0582654638a0b3b0f9d822ec3d16178b042582aac1936085b0aed82e2c2eb6089b5218c56f4146687d10f118248c6f6ac0310b168c9d44bce0c997818d444c137db0318b64857ec160e1f31294082aa38063e4d104df832643d5aefd14fe8c2d8464e9efd1ade5ba804129e16a52f008241416de495d0b51878e472861ee2c3e8c56f55ba215fd064caaf4589420b4ed5e8c5a9497021e170b8b876ec3cf615bb04838781cd6ca7fb72d7e87ab4183e1dbf1bda9ef235ba337b52de59055c3ffe0c99048e9281b2ba30c010ade87ffc3c821d9905cc87e643cae1fb70ee7834bc2e5e0aaf0ad7836042f021f7d0b7ebbb44103aded10ace999cc105dded184e185674105deed18564ba80529a237b506618356c16b6175b046d87a2c1b16178b05258572c15561f6b0f75828ac1896caa177a8828942d4a08a5055282a3c2d9e0ccf25d488ec4ac3e0a490b04878242c524cb10532858e42e8a0984ca68c32b549a1e4d192f39a5bb49a3ea0177a8828941aaa4a070b5282294154a0a8f0b678333d1a2223b12b4fa434613ca0cd923f78dc04810e0b950555831943d16dd40f7a8c2a2c3da6b75106028326588c1b751c4a8820bc1386eb51059282a3c11322fd9317d8331c138e9bc0f5a8c2d8dd4026673064cbca84120a1f4f4ca885bd43dea09f53a598fb14beba0aab0b558c71410f61e8b06c582f9c1a2e0d5b04ed82b6c178608330fe98244c14a640e9383f66547d4023ea11e5a8979c8a0589518f86b68041932f2a1042a85954120a1f4f0b51b6a45e7220a8f3aab906eda4a2fd11750097d7410f60a070f138232419920c09742885f4c10660a530fa1a6604af3637a17dc88778c19b2766ee928fa804beba087b05038331c138e1e2704648332418120c71742885f4c10661e45052987d0c199e0c6544288c7142e763ec506c5bee443dd67e82f428f214418ea7aeae428c5db42b6988518619ba80410661e450fa18333caf360c590b719696c18c6242123ad85b3d2e42b7910559bee447d89b7918519821cc19261fb328c89b1cc3c6a0a2efdc8c2cec3e761e8b0bc582aac3ed60b8b05b59166be723ea010592bba45f2c25f5d043d8331c138e0b27068bad644152a0819547094f14189237b52b4d6d647d402d1910419879143e860ccf23f79bf2c18ca16e3104482e54c25609e525d485b3d2e42e0a0e8c8fa804b9221f430ee99bf2c2f8a16e30b678318c933e9d20f748fa804ba063bb50fa1aa38535220917068b82c5c2f76087b053d8589d0ac2688eed48c58c4e7b99a91f5009740c3e8637b50fe98356c16b6175b0fad8294c3d160d8b0bc58212c15560beb0f7587cec2ed631c555106324610f608e7064b8a0cc7ec19491866e87af42ece1f670edd85eec120e16a7040b8321c3fce6732e448c30042d920a330fdd8281cd6ca0cc90464aac45ae221f310674831841282465705788241c790a1dbb0bb989f3bae2316c90519827ec3bf617bb053d8359c19ce1ebd0bb9821a417b9ab11860094a0410424a57310382d43a62309e34ea0825944a91a3118419970bcd6ca7556fe88fa804189634e737da67446114a0aa5068fad44413dd8d11851590714b189b51186ad82d6c2eb608db0f458362c2f160a4b0ae5878ac1556085b0f75828ac1896c110f888c30042d9217b10fd895acc2b6da111860eb2c0382230801056487ffdd40260032b0f829242c121e090b1482a042c3a175d05329f1abcc2357f90add698463b761e7b0b8ba5583f4230b615d08c30042d921fff7d70832441522169104548595c3bae0d370f4082a2c3e5abc117e08c784410adbc118619828cdd402e7e10fa19eea42dce09e70edd821ec3df617670f0b8325c19320cb1048285af43d7a0d570bee8fb1551c247ef3a599bf2c638a0aab0b5587a2c1b160d5b04dd821ac80fe0b1504b282acc15e60c6305f987ecc14a67710f3f0c28cd8bc295e15ef085b9c13ce1dbb043d8289c124e0ca70bb38785c192e1fd30fa987ecc2ee615937af0a688487ddbde1b977831d4187a1ea7517085eec112e6e24faf0c28cc2ee60b7306a665786e5f6087b04d39cbbb8bc30a3340f085b9c3dce09e70edd85eec10f61e170f538325c3fa608332efe8764c3f6617f30616607861932236757709cbec10f645831fb06bb862b7a1d930bc982ff49bba087b2050998942e86484906b685833f5c30a330fffa4b841516088b0b858257c3f660c97043d87eec907992e1f87087cb5b9c1a2e18fe98785c3b761da7053388b53b9c315bd241e832642b76167b2a50876ec3cf609270bb38785c2bce16bd3dd4820cc19a616ed05fe85a0c2c19a8e18ecaa8c8391c3632510ea90bebe1c31fff04afb8384907990e18b04955c3c1c315bb0fdd859ec3b76087b0f3d8785c192e15e734fe940bb9ec31fff750082294113e58c511d8aad83cec308a505529111b8ec3ea01156496d7bf6c369fd23fe6ed863ffeea010b5f87b4cf2fdab618fffba804154a6c9f05f76cd8610aa165504aa87814120a73b2e1b0d228c9f3e08550b2a82554120a6b32f6b0d87a58cc21fbb062a879543eaa087b26bf655862b7a0a330b7387c5cabf98561ae4199d63f2c3ea0106718c71416761f3b0f4585e2c15560b8b45406c5861592ea0105c2859c412e216291990830ac1b161eeb312367986137a0c330f69b118414fa167d0bf187f8c10260cb70587b49838cc30a3330f4901e42b761fbb2a50876ec10f608d30f0b8325ca2a21fb2e930df2742b7eea0104e19912ca0960b250ef08307414fe0cad18bb9d3ec10f60b4704e382e9c3cce0d173fd79832b88c3080104deafe859f420ad50b6a87b5413aa09d7047b85f3c133e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b1064c9d44c7dedaac98fffbc52525920c0f050782cbd089192c9860085b25d2921eb10bd887ec410e217290bdb82bdc13021f0d064ca75241516a4c9051282c957f11a4c98564830cdd402ab49045282a942d4a09770b3b856dd1a2223b15da48ded57142fb490efb82dc531624ba90b4582e2c3d16178b05f582aec3e76636b055987794172a0a650b148582521a21e48fda4c76b4c025bb49846dad44414960c4b25d46ad268ffa23674544821ec11ce0c970b5e82ac49bba5c7305e69307cf3464f630f0667527ea922c01044b85eec2cce4812faa4c5c943d86ea015ca4877dce3de15b70ba4830f44681b949863a8f93c40c25cf4f4a4d80bd52930b7704e78767dfe11f1498fff82e5c15ae09370f8683264c70dc1498fff830142eaa1f5504aabd9241a220b97056b9a61c126df649860085b243ffecc490f5882ca42e5217b7057b8283c130209295fc482c948ffa8a8911b3821ec2df608e70b5e8241418ee1f0d0b5182d4538121f310fa182f341219cc498fffa8125c892165704e79911c165de4498fffae1241a6e844984afbe126187eb788dc24c30042d929049064882a442d221f310f7d876ec2d4e72eec824ffc243b3e6986d024c7ffc2f2e0b773ac38303b7f1316c90fff85ca4141e24e7333773e263ffe1ead0f2f7de261a4a6286dbc4c7ffdd4029d894cc48782c638a0b3b0f9d87a2c2f160aab05c585d6c6f6ae3890b5282294154a44470b2778e263ffe47fd043d82c1cdce6d2012de58593b3b131fff051282c943c4a0d250b278227c17dec8890f8c9a5fc760269fd043d82c1d1762719eccc4c7ffc3e1afa890b2787ffdd4028189045282a94113e0bef3d8fb1d830313c8894544bba24b73e505f222f7ba263ffe1f55048291ff412de087b0b518325d38121f43063a9107c1219fa898f8c85a9591128a89654487d55a401ca89ec44b8a2315131efb0afd876ec10f61f177db078a26180216b10558b32242e4e55ef053d825042c0e0821066473226a6ae7ba90b738279c3b76087b04038289c160e0cc904649195cb551d889a8b1996fcd3faf201196b722262b761fbb0b3d876ec10f61e7b04938785c192e15e731cf7fc2726120abf658487cb51462176704738339c3b76087b053d856ec2dce0b270efd83264151647fd3dd4825542d625357055872c263d5a8a310bb3876ec2b76483cc984c5b241466abb10bd287e9410ca0d2904d987e7d9fe2162d0f86878b41932d4090ec7ae424907a15bb0edd85d9c15164d82dc84ec4243b5a0a8b5f04825548ffa087b04738f93b62130a8b7404876ec2b764047043d82d9c11cec808df04c3005081216b1055887a4413a20b257cb0b9025d4020d41065a8dc5c2f5e16a34e0487d0c6f6a16c306868356c2eb60b270f4585e2c10f6081b064d87c6c11ce0d35058687af41aba084cce04fa804df9616e30631984ac9752a3214498750263c2216a5440479026128215bb0edd9508b08131efb0afd876ec10f615bb21837a02612ce17676404c2f743d798809d7f887d54120a47fd043d85bec2bf60b67047387af417ba71570664857c4d9c5aff185459674b9fe31fff7500ba7c43c160b0b044a826543b2a31c5059d85cec3e7608bb0f458362c2f16084b0ae582aac1936085b0aed859ac1716175b0bd58226c6f6a0c990f5691e75f42247fd043d87c34deba1fc705b38239c19aa1ebd048282f742f5e1dad2e8183473d3e3ea0146b887b0c2e4adc410ec782265fa22f8010f568784565e21f250b0f82005d4027d172ac38336413ca15db0eed82f6c3d160d8b0bc5876ac14d6171b06ad82cec15361eab35e5a63c43c720b4120ce6cbc7d402bf71048285ebc2d465be71e5a9561c2bb61ddb05ed87a2c1b16178b0ed5829ac2e360a9b0f55b23c531e1a4f1843d8239c2d7a1ebd0bee83574f50d98f1f50085d34161add70e478c20041592ea0105a085e441502162937c487c8417ca769d0f1c6fdc61002ea013e8b9561c2bb61ddb05ed87a2c1b16178b0ed5829ac2e360d5b059d82a6c3d566bcb0ba682c35bae21e9105a085ac4150215fb0f9082c8410f61e3966b89da7413ca161eeeb8c7e342f1a0d5d0fea977bb9ae30a073430635c615169a710592832643d5afd1125d4bd9c5f42247fd043d87f1c19aa09050bd785a8cb7cea8e11bda85b0c1ab6175b0f4585e2c3c561fab05f58206c193615db055d828ac3e769a30fb38fa804114a0aa50b0f82bbd4ce38d1111d8ad4446f6a9a4119889a11b34e31d8f044c85a95b402ea010f5687844b3a647fd0482821ec3e1afd110bd782d9c11ce16a30b5e87af42fba0d5d05ee876b4c81e0aef06928319418b2a7b140388ded42d860d5b0bad87a2c2f161fab040d8326c3e361679058682e441a6a5e24c038c2005d40255874cc08776c17b60d8b0bc582a6c16961eab301582f843e421e38d3d8c2005d4020a6332e2a66049a7a2ca93415973bb5763ca310656b8ec317636bdd04038781c11a60ad3530878ec78162d8b10592ba80419329cb105b0ae6c43e861ec31bda82a2c2eb6178b051588ec57161e5b18524858243c12162926589b87b73634a074158a7ac333630c010b64971cd0c0217670fb3828c43ba209d10edd85eecc3260907064382f04ab8a0aa8cf58c20041592ea010f6982a2d9f4208a505528347c13de8d1164809c9acdd0623b10555a62c43d1616710fc4825c42dd616290540857943db20b95054282313056309050637aa3842d468930ce58f8505d4021f430f618ded41516175b046d85e2c14960a2b062588ec49752b8b1ce88b2383b1637c2f3017662c610020ac97500b2404e4d66e830b55826ac1b16084b04759407b81630c990f86920bc3f1e1ed3054585a959f42090529969c114eaaec7310fa1a8c451922c890e398dbb2d080187318600856f43ffe15d50eea82e7c107e0a3f05c08277d9462bd310bc782264c38ae4010f0887d547571bd3185929871419321ed30545ba8051c62cfa10482821bc2d46f93111d8aa384f53e0a2afc98fa805d262) (ReplayFast.packedGroup 6 0xb5990ad9877fc1516159d5f14b3a64169e16a530f4b98449701b599f8ccac3a59d32e5998fffb46642d4a164ec2ccc7ffc3d620b770bfb8303c3c1e170f0f7b85674a85df1998fffac3a412fdd1998fffa81a520d2159d0b27706670e62ff08c0ccc7ffc2d7e09df04df82afc13ee1dbf788c73a67d4025fa30fffbea64173e095f0b6fae464ee96159d48d47ea663ffeaa990eff83264ee96cd18d54cc7ffd453285193ba5828fd76c2f4997500a6c6345331fff064c828fd76c2774b373982c1c10f61fbb241eba6a5e933099d4a4c87efba93308b7688c652663ffed0990eff8283c12be0a3f5db0afc64ee966e730583821ec3f76483d064eba6a3a133774b064cafc643eee0b9f48d4856743f3dbf198ade828cc3ffe774b4b8c8788c124609ff04df87ab4e22597198fffba80596321dff0507828fc2d7e0c9d4d8cef8a416c255735d0872c661802ea01668c8590413ee159d5f1482d84d1463bf5547082dc43ce20d7106a49b90c9cf5cd198ade828cd0a3215fd05098584c3b7e159d2031af8a30a334a070aceae466cce609bf0fcf82afc2faec919864c87c74940df1198f8ea4c236233307504de74466180216c90fff8310414820d11054885a442f2e16d7069b87cdc2d6e1eb70f8e85815d832162d0696820041592ea010feba28a416c29c197d0885a94114a0aa5042b8235c2eaec90122fda3444dd0631c57e0cc8ec5316278f5354f67066164afc10f60cfa805f0026fb5497487b4c15160c9965f4ba8044bceb81904cab93446389b819f500936d4d9be47850edaa5003903316c90519ba80577d20d2904d982a2c193225e754748763cc61e0c5f041a832b5d0121dbb0ed38299c2b5a998104ca878949b6a161f0ffa876d58801bbe9f500b88c415166cdf45f4b2fa64562a8e8c5f4c26f41866ea01064c9ef3c4bcee5e9051282a94bad61e8f22fd901bc8f8a0aab0ef18578c3d161f2306518356cdc81e5e98fff92c5c195a42fb043d82e9c3cce15ad75c07a7a6180215bd0aea877542faa0bd70b7b82e7c107e08bf0bbe82bf415160c9976d085e3c2d4ab9a0d774e9ba417ae0cf70b7b834fc117e96e984efb9ba62b3a8730d374e4ba43d62179705bb85fdc3c1e9ae98b87baba63deeaae98aceaf8a43d5a7c2ef974c7eec10f60c97751864ba62d92c569567487ca41a1e09f76c74856dd39d31d9d0f08af8a359d30a330545a93a4176608b704df85675f752b368d274c5b2591d20ca90feba35a5b1d3159d5f1482d8551d30b254cc0723a7a1d216ff055fac3a62b3aff08e874c56f41466ea010f8ea46a55762d9a906098284c2c261dbf05b0bb5a44762483d0add82c943b761fa70f0b92e0417a608a50552828343d3e0c1f55b4e62c418e20b710676859fb66d315bd0519a46a5dad21e2304918253c11321e110f96aa4a5d551ed69d5d8af8a43c220b4ec6b4c5b24195208b70f5b8215c3b3a1e116b14715a7d402099518e282cec3e7608bb0f4585e2c10960aab064d8576c2eb6089b0b64ba8059cd21f290687827dc2b3abe2905b0925741a71ce69db3487f5c3e3aba68db34c5b242b3aba690654822dc3d6ebe2927cebe84374d391a958d4b28c334d31fff7500827fc3bfe0d3706078283c2e5e095f051f825fc3da6c06904ca8c71416761f3b0f4585e2c1556175b6434aa1a419ead86905b097e8c8bf66847040e98595e1c1d869f500ba6a4103a5fa2d434c7ffda0d1c8698fff8593c2d4a90696834f93442d7d9069867a85e7540d3fa115f14701a63ffebb61067abbea42c9e179d43d47bea7d40223b163d482d84164acf615d0882074d81663ab4d2071ea6193ab5a8c3d4c78456b51fba9f50082c9497527d16cdd4c5b241466cda90b2e879742dfeff090545832f411ce087b12f3a6605fb530b25069287894149e1def1d8087c7b9b530cad7cd482a2ce6e9b5a98fff827fc3bfe095f04bfaed8419eae9a8fcd4dfedc15169e60ecd4ffc257c521dbef4d4c7ffc13fe1dff04bfb58a42d7db1a98fbf85bfdfe1191a98fff8257c3ebe16df54a4606a62d929ea9170b878a44dd19ea986008e3bc3df609fb0edd85eec120e16a70b239660c18aa1e551d2b835e41282165124818d823d553f2a904a76aaa6199208c9059399c3be553ea017e8893a743eaa09053aab82dbc2d46d8a90fa185b0c6f6a083306ad8244c3d1615db055d8278c4a92096506b98357416ba1ebd30ee831fbb153ea012bc39561c796a408f0aed8776c17b61e8b06c585e2c3b560a6b0b8d87a6c1676086b054d85aec3d56f3290692878943fde0a9f1d80821ec11ce1ebd0b5e835742e9a0b0d35709789560621fd505e68a763e653ea014cc0b23c5f252f7890ff7a74a4161a6517054fa93c476019d298400830cdd402178d0fc68230415020ad90590878e4ed3a2a8f053999e1bf25308010f8a82a542cf20a3938ed6a4a6144a64817500bf44497528129045282a94153ea6710ff7604a7d4021ec33e8b6f8a614661fff6b14876cc3d6e088f0eff87ab419327fb6eb14c7ffc115aba290f5285b5c2eee602f0f2f6e8a63ffe8a290b5b87c3c15be602f0aff628a63ffea2290f9b8243c2ebe602f0f7f688a63ffeea0177648782c12160d0b0585822542d2a09950aca87654638a0b3b0b9d87cec3d160d8b0bc58572c15561f6b042d820ec3dd60b8b0bada80a415ae1ed70fbbaa52412bda029e0e4b1725bb92dfc90b2b990bbbf930c995ee48ded5679208010564a4f24136215b10ed885e5d3cc27003045282a94136e1e77053b9fca4149208c524fc939a43d25b3c9868887c34bf0d93c9860085b250fa20c9127cea2a242d61bdc98eeb9911bbb931eb105cb85edc15ee0c991bdaa9724114a0aa50b529111c2b6da5c9ade5afe238b93175504aab872593921eb105cb82bdd8942bf88e4e4c30042d925bfd064882a4515121f30f0e4c595c2f6e7046e0e4c7ffc126e0d3706078283c165ef848f764f05242c0ad6c8e764c28cc11ce0c972d358fd83ad930c010b6487ffd55920c910548822a41a6e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1715064a856741802ea01054582c943c4a0d2504a782a7c3fde1e112f00a92e476025bef0b2a824143d7a16bd043d82dbc1aba0b0704c385a8cb5fa080706038581c127a1dbb0bdd829ed60624c8f046385c9c2ea20bcd04e88783412821fd506a0878841a8a09136efc8596481d2218f470085b6bbbf3ea0154acbd2e43d164bb312a4637e619ea6673040e82a2d4bf20a2542fc697e7f3f20b2542fcc32b5a371f9f984a7832b5a3720b630f1283494153e1fef4f7c876ec2b76090735b296bf4eaae1607053d85f9c178690a0cf7cc5b4d3541eef98b64828cc3ffecf790b2e8797412ba0a370f17820fc12fe16ff064cabde4cce6081d0545832f42ece1f6704738339c3b7617bb043d829ec2b760a670b738219c140e1dfb667c832b5b1f1ccf9f500828942d4a08a505528293c3e3e1def627cc7784dd064f7b11d8a4343b1f3ea01507c8293c1a5a6b65046483325fb523cd720db824143cdda0f98ade830742f7e72252a9782ff42f2617030fb66bde7e3320abee7bcc7ffd80f2d1b90512aede4179e0b2f5b2c87f3d39d20b2506476ede7f0f20c9969bc8575d66f217d74e7482c943f2db379f50099b4ba6f3c47940cc87b4d78b2081d5ebc834b5d3d1bd798b64828cd72f21fa5043285b7c15160b250f12834943b1e161f0577939fcd6ca16d325306e5e61516c9793fdb92e0567721e16e4bcc5b242b7aac410592878941a4a08550b2a87814120ad2790498ac9e4c4967515277e8cb4410f61e8f04c782d1c138e0ba70f338345d292215ad2bc59cacc2da66b190f449951412fa6c6905546c9e6a65ae278e93ce89e4ef82e2798696a0ee344f3624b277e821ec140e0b4704e382e9c3cce0d172681856f43d1e098f4c209ac642da609433f73711e619ea0b25532c7e1e63ffe1dff049b8257c147ebb61067a85c943ffe90790bce935cb20f3e9a905b0a3965e2b1c079f500858b4f2eef1b90512aa6e532b20c990f5685ab5b3721ed35e2c82075d3d287b90b6fb27630f730a8b0ade828cd47720b3162308284c16fa0cfd4d50acee63b760b250add9ad94169da3b9fedc82c9507730b4f64ec7f6e62b7a0a3375009bed537527bcf042a8781414261e1305be833f535421e250edd87a7c2f0e16c7210f766e7d402f80137daabba353731fff0597ad9656371f1b98f69b62e363731ead0fe7746e703729eb90edb8273c115e8eb8c0dcc200416020ad70b9ba3ae33d73f6b9067b82e7c1a7e8eb98f69a9ce3ed73f6d94b5c8783d6db196b98ade828cc3ffe1ed36c5cbc9642c461e2304918348c2f6609ff064c82a2de062a2b905b0ba804e4eda2b9ee5c8307418feea0149cca32e3b973ea0104a785a94bc020905465cf5ce416ddf4b9f50085b8c7a2a1ddb04b29a7e3497317670473876ec10f6090725c2762e7b6b2b6d9445c82a6414ae8558c45cc7ffdd402a739056b8273c3b3e0b9f04af85b7de4b20c99476c82a2c103a97390b529674c120a17af6b9cc34b4836d97398ec7877852461a7398fffa4ce43bfe09370597830fc147ebb61792c833d5cb32081d5f1482d85ecb193398600856f5d4020c996c9c82b542baa1dd50bea8575c179e08bf792ca3b641516081d0696906dc10de090547d085a95db42178eec9cc56f41466f43906098284c2c260ab70f5785cfc16fa0cfd792c82a2c103a7fb705b0aa8e43b7ef6390b529ad947e029aa0fb1cc2d3c183a167f06008f93ceeea1f670bba85eecc326086705e087f0419d9aa39f500833d539d2483d05a7856ec3b761fa70f0b92e0417a608a50552828343d3e0c1f374193dec4762ab68fa1ce50e5a5b2d439f5009bd4b2873080104deae7642daa1ed504ea82a2c3e3aa83976ac87b7b50730cf50696ba8052fb20bf50b0d8346cf6821e8b0425820ac2f968fd9623085a94171e1de111d894b731fb3ea01048287ebc18c662eecbecdf9ecc65a087b047d8799c1a2e55e5750082e3c183a1de10aef8999cd8e65c7339bf8586c2ece1f670f45876ec2f76082b048387e1c2d4e081706438591c154e1fe711d8a976591b2c360d2ecfa804c8fa875904aa90d0373b3ea0158ecb88051db20d2d78ec72767d4026fb5640c7c767d4026316d8ecc2004137aea01067aa3b642d321e9904cc856644a6e159d52aca4b2416c276ecc76cf0665edb3081d792c6db6610020ac90fff82204190217c905db82ddc19ee0c0f0b87bc96419320a8b040ea4b64a306d2d9867abb56325b388d9312593bf4ea2a5ce9043d9128c3cce1ef74200aed64d6ca0c1d0afb833743d7a17670fb3876ec2f7609070fc385a9c102e1647055387f9d91b3b361694062367d4026fb57c00abba419ea840105b0aed6417120c1d0afba0a8485f6087b047d82d1c138e0ba70f338279c1a2e87593192b26047239875984aa829553361bb59b8f2826dbb6b31fff0b169e5dd16b20cad060762d6766b20a9942ac6cd663ffee35906568257bc6b30cad0fff877fc165e0c3f051f822b576c19d59d57487afbdab3171d582c6b5663ffeea0105528229417de7b1f044f655663b3eb0e8f2acc22954ab30cf50acea81a30ab317cf4ae87e5663b3abe297974987a332b3f80137daa69a352b308010b45a59641501f1598fff8283c12be164f72cc85a942f3aed6122bf7f966180216c90fff859043e520a0f0aceb58a31cb30b257b2cf3d8540d1b659f500833d4cffd965985358356d6231a6598ade82a2c2b3a8a590afe92e04169ebe290f0b8fc04c3d18a59f374ac3a3e4b31fff4a2c833d568b2c25933398283b84b31fff5e2c999cc181dbc598fffa5744cce609ff0eff8257c147e097f5db06d1663ffe6673049b651663ffed05905cb8295c15ae15d7051b824dc2e6e0ab70beb9e5dc2b3a162d582cdf0bd7c51d059860085b243ffe85994ae8a0665cf3216410b9487ca4141e0d0f0aceaf8a52f320c995f8c9804b2f331e110adb79e663ffebb99051f834fc117ee6e8ddccc56f414661fff71cc8788c124609ff0545ace6619321ead288964e66120a81a8f1ccc28cc3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeda504a78226410020c017500bec94137e1ead0f0885815488aca310fa18ded41ab60b5b0bad8236c2d4a0a8b0f458362c2f160a4b2df7bcaa4eaae0abb0b35828ac3e760c4b0fb18238c10660913357099e1d44ca087b581885d4413a20bf904a082b649e89a2658503aaaa384cbfc650697b6c93f8cb9c655e32c5f3c135eeb24ce32c30043ffe84650b2082bdc141e090f0f87bb6942b6efb254e74827db08cb1fff483287bfc2bfe0c3f051fbb6942c9efb250fffba6a43c2216bec832c30055f4a0a410eeb85adda232efa504e1a73a43fadefa5e9d28215b5f4b8fa567d2c5cfd67498fa58adeace942bfa0be305ff85815488a09c30edfa73a5a74a0b4eedd2c7ffc1a220b97052b824dc2e6ef3a5855bace962c0af7c4e9d2c7ffddb4a1dd7057b85f3c2fbe0c3f0f1f85cfc2c0ad0c4f6d2c30042d92ab25051282d55d64a86a50b2087ca4121e0d0f0564ba8042c0aa44504e18330c6f6a09f706ad82d6c2eb608db5f1482294154a1e8b06c585e2c14960b6104bb859dc2b960aab05f587bac14561f3b06259587c476231c572d861a962d92fca5065487cdc116ed1190b02ba8043da608a505528235c2eae09c31bdaa34444762bb48fe52c7ffdb64acca50f7f858155ab2a444e652f22942f86160552228270c6f6a1ec3046da2494149608a505528312c153e1fef25d4ad443914bd0a55852822fd7649b0a5c852adc93a14b16df5d92642962b7a0a33067aaf8a4907a15bb0edd8785d764a0c13050982ffccdae160552226dc974e4a1ebf0edf85815b489a725fd9282ffc2c0ab024fd92c58150c89bb258b02b6f13b64b1f7f0b02ba093d64b160562926ac962c0a09bd061987ffd8a4a9d256e9285f0c3f860823051187cdc121e8524ee92fb49548899d258fbfba093da4b1fff4692b5494141d8d258fffa549413fed5258545bc4932a4b1fff789282a2d5249c5258657a57430a4b175f049f82ffc177a1fbd4ea287bfb524b1dff051fb5093124bea0141127c4962b7a0a330fffa78942f861e230491827fd488ab39904e1826fb3c4b15bd7412a68942bfa1eb7044782ffc9702a4450f0b876ec2b76da25067a920f57c51da2584e1876fb344b0c010b6487ffd584a16410b948283c121ea4450fa18270d784a09f6c112c8ec4838a0a2ade12c7ab41932236744a09aecb584b1fff621287bfc147ea4456a12c270c3ffe16bf0592a81a3884b0c017be282905a23209c30592abf13d04b1fff0f1b8203c12fe16ff7be26c096137a0c330fff87f0c10460a230f9b8243c2ebe0bbd0fdebb5143dfdafc58f9ba81a43fad8fc5adeeb3b23ef8bdbc5051b85fdc3c5e17df041f85dfc15fea44504e1abde3b78b080104debe7142d321e990acc8315c3b6e09cf05e787cbc2d5eb6590fe7a9714191eea010592a9565cab2159d055282b3d7c5208cf05b09cbb42c71a5c58eceaf8a41516c444fce2c26f41866d8c5053e85f8c3fc60813065b82c3c15be1f3f5c62856fc1516a6c506a782264173a16a506568270c85f6087b33bf85a7c3c4a528b04f08338445d5a6c5a73787784164a92c5648c82074183a0a7f064c832b53cc28561042a821ec9c8d92c5f50082294154a169f040f9f1bc1672406f0b458262c17161e8b06c585e2c2b961f6b0f75828ad21c223b12b2387a1562c1b8c5867aaaba3b18b0801686287c0415ae15d7059ba911413869484e862c26f418669145063e87f0c10460a230b0785d7c127e0bbd0fdea75143c9e08996ea287b4c15160b9d0b52a3e841a5a09c30f718576c17b60cad0f4585e2c85f6168b06ad87aac10f625e733bf8327c3c4a4d65048293ffbba8bf9590f5f675173ab2ed458f6982a2c19320d2d04e187784164a1ee33ba58576c3bb60bdb040e87a2c1b16178b0b45821ac3d560d39059c9711cc3ce8fa0c8a2f791416ee1d9f05cfa9114138695590fcf77917f48a0cf55322a1914100209bd056a85b543daa09d504e1b29134c8b08010640a19161386a444fd22f691419eeeae8ed22fa91415aa96e8f522eaba43dbef118e522c7b7c3da60a8b750083265588a0b8f059287785b17231c5059d87a2c2c360d2d0ffa6b1162d4ad4456c5c87655d402e444ea22fa8043d2ae4458696991f3488bd8454422711162d4ac66152ac87894159dd845860085b2410820ca90b2bb5263108b0c010b6487ffdd402d0850f0582c2c132a1d9518e282cec3e7608bb0f4585e2c109615cb05558326c10b615db05c585d6c113683850b2087ac43e520b970bdb8283c1a1e088f71c2820742b3a774b40cc78e17c9a209f74fe8b58a3070bea016542833d4cffe774b040ea6a141932a585051982ecc2f6617370f07b88c34b0bd4390519ba615130a15b30ed985c3dc461e985867b82e7c107ea430c4c2c20041592ea017268826c42b621db105bb85fdd750a0b890b52834b57a020cad5dac92c3cbcc242fb18bb9d55c10f60b4704e382e9c3cce6ceedd42c26dc6d6a0a48cd42c7ffc126e0c0f726872a163ffeec8504ff877fc126e0c0f0597828fc12fe16bf72cca7214103ab598ce42f9d8540d1ec85ab8ea921415ae15d7051b85cdc156e94859e64bb5642fada4858adeb62143dfa1e0f5b34826fbb10b88855442856750331a885dd34822fd8331888585bb833dc2fee9ae8e842c20043ffed305044087ac416ee0cf70bfb8303c3c1e170f064ca5c143dee1ead4e749cb05a3719705867a87b4cee96d8b9040e82a2c144acea1042a82c943c4a0d2504db879dcacfe0a76e982c30042d921fff6902859042f621fb1043885ca43e520b970bdb8283c1a1e088f064cbb814cce6081d0545a6415e2220a07043d8239ccaed9905860e877dc164a0cad0adeb3b2410f60c670f338279c1a2e6a6f750082294154a0977627c859dbdc0b08010564ba80413ee1ead4e74856ddfcb2159d05b0a2814144a08a50552825dc2cee6e8327bdb2405f8318a05854599774bb0616e6e902c56f414661fff777c87bf4176617b30b9b822bc1afa08fd04ff832651bf209bf0f56b46e4144a) (ReplayFast.packedGroup 4 0x3ffed415054c8595c2f6e1ecf0597822bc3d5eb3a4ea0ac2b243ffee8150f5887f242f2e0bb706078783c2e1eb3a4f40ac2b2418661fff717287a94134a15a50ed282e9419ae16d70bbb8573c133e159f052f8797c1abe0b5f046f8337c17921e330599b4b942f3e1ed3054585814d6de9ee541f282894164a1e2506928563c143e0cef044c82e75250208552b3f60f961932bae504aa999cc4dce081d3a5982aac2d561eab0f458362c2f160a6b0b75828ec10d60bdb0656b7b94183a085f42b0a3f1410f60b4704e382e9c3cce0d1764c08287c1a5a3367066c8e29bbdcb7b650ac767b962bc21de104f0833842b1e0c9905ce85a94195a42fb1c49821ec19b2677f050f6eb96e446081d494082a942d4a08a506778563d42220a1ee972c33d59f12ed58f172e8d94103afce5052baf193f9cb1fff7a728775c1a6e1f370b5b85675f64a1fd6fa72c7ffd71ca0af705078243c3e1e159d04fb8270ccce5b8e5ed9287ffd11ca0a3f069f822fd674988e58fffb2d95c1ca0be359d2857fbc1cb1fff6fb287bfc187efb25064e85afbbecbcfa579d2b4294173a9b655bb28793df649b765fd92826f418661fc304118288c17fe0bbd0fde858153a899b658b02bdf142b3a1dbee5b2c7ffc2f861e3f0bff827fdf64a159d04df68d962b7a0a330fffb6e9584ca1efd04fe85f0c3c46092305d985ecc116e0d0f0f1f85ffc13fe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124)) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 47, 65, 77, 86, 113, 145, 168, 193, 207, 215, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h47, h65, h77, h86, h113, h145, h168, h193, h207, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b23 b32 b38 b43 b56 b72 b84 b96 b103 b107 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x383ffa0ffd03fe0dfe87fb60fec0bfd03f686fb02fb701f601fe877f43bd81bdb02f60cf6827b403d83ddbc1dd80dda1aed06fe057680bb61cec0ced0276863b023b702fe007687db41ed80edb0db605b680db433f813fbe01fc1d6d06b6815b025b402db0f360736819b434d814db809b071b418da046c186d821b001b43dfa0efc1fade0fac07ad0dd682eb00eb61dac0dad02d6866b026b700d60f5683ab40d58355b05560156872b419580dfbf02560c56822b43e581e5a072d82cb074b41a5a1afc192dc12581c5a062d0d160516c0458385a0c2d0c16057ef0416001687f340f98379a0bcd87730673405fa1cfc1ecdc1d980d9a1acd05660166c3998199a04cd0c660466f803307d341e9a074c1b4d05a6c06983a9a0d4d02a60ca6e094c014d0f268393019361a4c0a4d0126833f07137831301134309a084c004d87e303e340f1a1b8c0b8dc07183b1a0d8d04c600c6c09f831fa1e8d07460346fe1a8c0a8d0146872303234091b0c460446802343e181e1b81c306c34161a030c1d0d834301434321a090c010de1e0c060d0d06828300834381b060602068203400183feb83fd01fd411fa00fc1bf582fd00fd43bea0df405f5f0cfa04fa807d43de81dea06f586bd02bd43efa02f41cf5c19e809ea18f5047a007ac3ee81eea077501ba06baf02ba0cba825d402e83ceb073a033a869d414e804eb831d011d430ea0874007587ed03ed40f6a0f7c077df866d06df4136a01b40b7d0f5ac06f81d6a06b50d5a0ebee0ab402b5065a812d062d608b400b50f9a83cd01cd786cd02cd4066a1d340d35814d064d4126a01341e35c1c680c6a1a35051a011ac38681afa0c3502be021af860d020d4006a1fd40fd503eac37a817aa03d50eea02eae19d409d50cbe807507b560ed40ad5016a83350135786350235412fa017c00d587d503d5436aa1e7c0b55c3aa80aaa195500aa0f2ac1ca80caa1a55052a012aff062a022a8615410a83f2a0f95839f01e54372a0b940395c3b281b2a05950cca04cac0cf8032a06950d4a054af014a0e4a832540928312a0895802507c541e2a1b140b15c06283a2a0d15028a0c8ac122834fa0a7d013e008af838501854342a0a1402150e0ac1828082a0815000a0ff2e07e41be505f280f9077960de405e504f2807903b97871f01b9415ca02e40ce58639003943eca07641b65c16c806ca1d6506b202b2c32c812ca0c7d00b20f32fc1cc808fa06650c3e043e809961c640c65023286190219700320fd283e943748174b01d20ed2836940b48334bc1348034a1ea50752035286a960aa402a50e528329012970c520052801f41e480e4b0fde0d9282c9406483a4be0d2405250c928249004941f7b03de0712818943778344b828900894177a1c241fc583f101f14378a0bc403c5e1dc40dc502e28671007160ec41ac5056280b1073170662026280ef411883e8b0ede07a281d143688168bf80d1075141a8a0544194504a2c02883c8a0e4503220d22e0a4402450e2283110111618440845002287e1036f7816f066f41f0a07841b8505c2c07081b0a058504de00dee09841e85074287af01a161a841885044283af01af7c3578157a02bd0e5e065e812f6050419050c5e822f024170082005e87cf41e780e7b0d9e059e8301406780ff3c37f03a7a0bf901fc0efcc1bf00bf219f904fc00fce1ef80ef9037c86be02be61cf80cf9027c863e07de7e0f7807790dbc82de075e41af302bc0cbc825e402f03cf3839e019e41a7a1a780a79809e071e418f204781879e087800790fdc83ee01ee61bb80bb901dc876e036e7029e0c9e806e43d70127b075c035c804f435701573e1e3c02b9071e818f068f43973051e025c862e41170017387ce03ce40e721b380b3980ce074e41a7205381939e093801390f1c838e018e61a380a39011c870e030e7011e021c860e410703fb307ec0e1e86f6417b0187bfe1dd80dd902ec86760276403b30f6c076c81b6435b005b38736010f419b204d8183d8636020f411b200d81f59e0f5807590dac82d600d643ab306ac001e87f741fb80ab381f706f7432b2095801598796039640cb21a581c59f062c05ee80f7408b030b20859801607e641f3207981b99c17303bba1d9906cc06eec0b303332099900cc0f4cf074c034c80a640bb80933044c0cee87c640e3013bb807706c6406321edc0edd8146064640dba09180119f8786038640c321a180a190d6ec043015ba0c19020c040ce001802dd0df487370337603e80de902f4867a0137787ba03ba40dd21ae81ce90674c09d031ba08e900740fb4e0f6807690db482da00da61d680d6902b48237005a7c01b83eba0f5d0f3403ae839a61b5c0b5d0534871a031a701ae0c34821a400d03f5307d403d486ea417500753c3b501b5205a90cd404d4c03503aba1ea906ae0754e06a81aa9055480aa015761ca80ca90c54822a06577f005407948257402b80a521929824a004a41c5206281a29c145004521c2906140214c305010521fc90f2e05e4f01e40ee4837240b90339209c987b2039740cba0ec806c9c3590159202c902640c64c34b8119200c90fa407a4f81d206d24169203481d4906a4c0a903292094900a40f24e0e4806490d248292009261c480a5d062481120612782120097400921f880f8981e206e24171203881d89c1b100b12198904c400c4c3d101d1206890d440544fc051039120c8902440444802261f080f09038486c202c2701840e848717418b81a1302840c848242402103c13c1c100c12045d01040604c30b810ba04090404002ee00081f9d0ff883fc01fc61bf00f9d05f880fc077c7c1be00f3a01f10f78077881bc61af00af10dce80bc033c705ce0278863c411e001e30db805b880dc43ae01ae3c07383b3a0d9d02b804b8c02e03ce20e7103380d38e0a7002710e38831c016760470187104388667001c7f87ec026741f6207b0019d0dd8c17603d3a1db102d80cd8e01b01eb1075881ac06ac60e9c0ab10158872c032c7812c062c43e6207300b310198c3a601a6205310c980498e01301e310318868c028c60230069d0d4e860c020c7c00603fa20fd103e8054e86f460bd003d10ee880a70727706e802e88674413a003a30f68076881b4435a015a3c05a039a20cd102680c68c11a001a21f5107a803a8e1b5003510ea88154032761950095100a8879403947e06501a51052880940714418a302280c2881274313810a38014022741f2207901b9182e400e443b220d900591e1990099100c887a403a4606901a91054880a40724706480248862440138112300480f8883c440e203623e0b100311068887c703c740a230c880488804443c201c2381840684414220210071d86c702c74063a1c100c11e04100811000887f80747607e00be101f087780378702f004f0807843dc01dc303700d7082b841a3805c3f87380338409c218e008e10070c0a381ec207610db005b0e03601d6106b08158065860960191d0f3083980198786980298404c21c600c610230c30c010c200610fd007d0e07a01ba105d080e8076860da005a10cd0826807a87c0d4035420aa1048e0150804760ca004a10c508228002870f90079086c843c3806430e90070e8148432401243c02403c420e2103100d10c14403842061d02100410e00201fc107e081f006f060bc003c10ee0837001707e19c009c100e087b003b04358305600d0e80b0439801983813006304118200c01f4183d001d04143a1b400b41e03400d4102a086500250601400e41032086900290701200e20831040880108300200fc083e040f00043be1b8003810ec0836001604330300c00f4083a0438380d0386a002a0405020c80048186200220401021f000f01e03001d0106808640024060c1c01010f008380018070d00050080804380018030200020e8207410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e2985e587f6c18761789051985fc413a522298f19830ac12560b8b04a582b6c10761f3b0b09858cc5f9309e30fb9826ca4f930c0106648bb243d7608fb0b9882cc43f2216d106688a72615521e4105038fb2617761dba9764c9324199136c98b0982be411713ac98f8d8252c3b560cb89164c30ec799309d305194b326171634c98b5585ce249930807058382aa46193093d1064c5b443fd13f4984ca8306446620a2b0fc587d2c3cd6175119804f526102a0a0896a4c23242c2a16950514836a415e531498464857e413f20ae90ba84d9262dc63c49041d82e2c2cd617d90afc4f1263f7a1e330519858cc1a8608d30afc859ac3cd60b8b0fc58f4241a76323095c4c78cc1b16084b05c58312c10763d09059d898c253131fbd0f1985c4c3fee16331ee8820ec75130b8b06c54aa2649621f889944c7ef47e120a430519820ec3c760b8b04a5830ac105637089f84cd4c4516237099198821224e1309b304698582a561308e906aa4cc2613020bf105144f4263f7a0adb041d8584c14860a329484c7ef43c6622090b098290c19c60a331d04c26cc1076320985c5824ea44131e33056d87b6c17160c4b049d828ec136608d305194ffc63ed21df897f8c78cc1b16084b05c58312c15b6083b059d8584c6be30a330bf9826ca73e31e331c7882e2c1856093b1198826cc109217cb04158312c12961edb0f1d8584c2fe60a329c78c78cc3b960adb041d821242c260a33119885fcc125609b304a587cea7ae308fb067d87aec2b760a8704c38c98262e31e1504f18a9c27ce31fbd1668878ca6ce309e10fc4499c63f263a718429835c254e31fbd0efc859ac3cd60b8b0fc582b6c10761e5b0b09881c62c663fb18681833f25f631fbd0f198340c1b2623b104d94cec618a20aa891d8c785413c616130efc82b6c73630b8b0b354a6c63f7a1e330615858ac12560b8b06258252c15b6083b04ad87cec45a12cb18efc8d2c617720ab89258c88c42dc628b18f198772c2f96082b05c58312c1296093b0f6d878ec6c61233184648586418320a289a98c78cc1856092b05c58252c15b6083b0f9d8d8c62c2626318519858cc11a6323185b9826ca44631fbd0ee58ba443f7a082b14688252c1a061e3b0b194ff4611921e3304d4836a41aaa1e1504d98364c49c13dd1840082d8419c2098092e8c7ef43c660d8b04258792c17160c4b04a582b6c10760b3b05ad88b462c660cfd1668c340c1b2624d18b098e34613c609b29468c7ef43c661dcb0be5820ac17160c4b04a58596c12761edb0f1d833f42c26163304f18a5461b2609b298a8c23243f7a1dcb041d821242c6616190fc9828a419fa162b1628c312c12b5345185c58312c2cb6093b0f6d8dc8240a3087d0bc189e425f230b23069187cfa4f2308430ef94ee4617c60b2d0af687c2a472308010425826ac6b23292104c04964610fa0bb505868783465220cc30f014ba4619fa369185c58596a4d2316131d48c9f8414752a9185c9858ca6523087d0586878342d061fcd0fa649246197215ab0b25858ea61233711061d482461716083a9f88c20ec5e230b8b0b754dc463f160b9a9388c21f4138616c30b164cc4612661fe31d504f44616c61df29688c312c6a2309ab045c494462df628e10fdd87b74422309670bde4f84615522e118f74878c26c2317bd0f6e8a78274230cc905f4857a43c621749057d8d046177617fa9208c26841661381186068a0463db60c4b058d480464c820cfc9ff0c32e41a2637e184d589f8618961eda9df0ce10415512be185548201c3c0e1ebb063d8299c1a2e0bbd14f0c78f412e531e18664824cc140e0cc70f338785c6cc20aa905de85fa41a7a1fd50af9825ca49c3086305794e38652c21fd49470c3324126608fb0b7d87aec3f760807050b8259c15520973069e82ef25ac30c0d045c87c6c12961daa94b0c225412e531618add8249a42c3170b04b94f98617761e669730c34f412e536618f338785c74c32a010bde4a9863d760b869930c7ae412f1226184648355411d20d889a30c299c3d760da69c30c5dcc149928618f9a8313260c31e3317208d0841a252fa1849d82e2c2d561f389dd0c23243c6609b30f9d8252c125616910514496863f161e6b04fc4a68612b60c4b059d486862faa2a0104de8285c4d431ebb05334ea862de61f629550c35cc12e532a18fde878cc1b1630a118104d2863f7a1e3306158d70461430b8b065182a8c69012f218f0a827e26e432e41109049c863f7a0cfd06ba8e9043cb523218484832543fd12d21855c876e419712521840a85c942d89292185ec822e2624316bb0f20484863f7a1e33151082a8c4842214104d94a8863f7a1e330f098244c194634218545826ca48431fbd0f1982a8c698130218fde878cc1b16084b0f2582e2c1896094b056d82cec16b62ac096e0cdd04145135c18fde878cc1856162b049582e2c1896094b056d8256c3e762ac19720826cc1516214104898d3062dc60cfc9260c24f4155138c1861e82ef25183093d04ee82aa241830cc90b8c8226415513741850c8354417a13b418efd85fec3d760bbb050b8799c6a832a0105de4950611921e330be487f241365214185458218c1a252e4186458278c1225264186318344a74831f8b0f0d4a9062e921f491120c2c2478830cf10f204b1062cda1f4106c8491063f1616da9c20c7aec100d2841867e8260416b6094b0f254be061716083b051949e0618c61f8c9dc0c31a42f792b818bfd8ce063c822381858485d227b030c63067e4b6063c2e2a011f404960618021dbb0bfd879041a1217489f40c2bec140e1e671340c5cc416620cc905de85ef417d2166905544d20615b61e129240c2a941a460cb89440c2394124a0d549040c30043b7617fb0ba487d241a122b0184788790266031e050f7c48c063c2a09e305fc4b406140e35018598894062da20aa89c80c2aa43ea21e409880c20543d2a088504224b8062f3a089f043f879fc5403300104994c806100208c90b37835bc13020a2904258312c2c5530018f458262c12e5) (ReplayFast.packedGroup 6 0x2fa8931ac78cc16e617731e1a888d672d20c489e1ac23243d523b59141a8584a706b396904244a0d62bc6170d1cac480d61aaa0beb0ff582e2c1896174b0b35828ec4a32163305568da126bab08c90f1985a54135216e506248a9543b952ed58464883542c66083b0f1d82e2c12960c2b0b35820ac145208490b0a87da43df120d58464878cc42aa0c490ee585f2c17160c4b0615859ac12761feb05148585413f22fc906aa485563c66389514ca85a542f0a2c55152ac2e2c2cd6093b1c68827e258ab08c90f198772c2bd60adb042487b946b2a09b3069d87cec3f16094b0f35824ac3df21f6905144d65613c6259584b18584a732b1df304b94a6563c662a9504d98785413c60d5504fc8e6c417d52a958464824ec3e760b8b04a582fac125626a49c4ac78cc17261f730bc98e6941ae12f158400823243f7a1e331a0a8320412220d110beb85b2419fa24b118b88596c12b60c4905c58312c2d96083b059d858cc13660b93160ac5e4c1ae1341595f28905610021fbd0f19826041b1625d105c58328c15460adb0b094af96100208c90fde878cc2c6a1e350b6f8ed1450ca236514c282e2c127609b30f0a8bd941aaa09a90fb28339418920bcb0fe587e2c2c960aab0ad58fd9615b20cb897b2c5fac3fd61f8b062582f6c2f96218491b2c78cc16e616e50bb98e99411921ea90b2685a6c3f161eab0bf585b6c70c93a65862485f2c3f960c4b0b2587fac3db615ab1c32cdb241aa928658464878cc554a0b930fb985e4c734a0d7106248772c2f960b8b0625830ac3fd626a49cd2c23242d961ecb05c587e2c185617eb1352c28a42c2a0d549552c23243c66372504d9824ec3e760b8b04a58772c1076092b042489614146537258f0a8278c544a0c4905e585f2c3f961f8b06258592c3bd61feb0f6d856ac1aaa1613065c8258c170a1ee49512cff14171616ab0af582fac15b60d550b0985e143dca17b9065c4ff1611920c2b05d5859ac14523ec514d48584c73e21edb0fb48312c3bf209ab055c856e419713ec584648d3141aaa1feb062585f2c135608490fb48b4843bf134c5846485e1469621df90fb48212417961f8b0ef58258c3dc93b458464878cc2c66083b061d828ec3c76281905c587e2c1896094b04e5830ac1756166b049d87b2c17361feb0f6d820ac10923d850514858543ed20d551dc2826cc13c62cb10b094ee163c660cf30472829b41ae13d85846482b241352305892c2c28a42fe2235894c2c772c3bb62185862487ec42f6216529b42c78cc6e0a2c8506898b90416e638d916024b21611921edb0aed8312c129617cb0565831243d5217d09b82c23244a0a2e41056d8576c1716094b061582b2c5b8125058464878cc580a0b8b0615824ec145209b30b0a8dd043ee60ccb06aa8592c10352c058f198232c15b637410be88344c16e63ba09ffcc2004654209809bfcc7ef418fa0a7d0b3e879f412fa27e9179c888c44ba2084906248cee446f208010464824043fe230b904d48bde42c66083b061d828ec17161f8b0625824ec19761feb1fe84bde63f7a0d9306818816453522359051948de6100208c904c08784412220d11058885b2462e22279042987e4c5f620d71049d82e2c2d9522798f19858cc10760c3b05c587e2c12761ecb0b4d826cc10c62b990b268eee616ba175906b84cee63f7a1e330f8182c0c6dd21633041d830ec14760b8b0fc58312c12761ecb065d87fac3db63fd10b098278c13661eb50b468b8641ae130b984008240417e23898979cc23243f7a1e330fce8217418ba16d704e4822cc73d22e38929cc5aec3b761ebb05dd8299c3c2e3540971cce3a442b215d1191c8318c447132399a3487ef244730849062487fc457b20d710429858cc57320c3b046c87e2c1696169b06c88593257b316cb0f6582e2c3f1617db11644d766100208c90fde878cc44620849062482ec4158238990fb485fc451b20d0304318f26469b3163318b88e82271b3320904d94a36678b20d93102c828cc46b209e30b098ed663db62b598625826ac197123598f19826cc13a60d3b12acc7e2c3fb539598b26885a42d3531598fba8783242b3080104c08362c171616cb0ee5820ec18923a710b194f1661002163315cc878ec1582094b1b8c4c1667a920d54902cc20ec14760b8b0625824ec3db63e7095ccc58cc15060c3b1eccc7e2c3eb52d998fff82efc3b5a0a3e9cccc7ffc2b5a09ad0f1f486663ffe1f570ed68775a6d330cc9050385c9c155216d1049648a6654d2081c9e4cc7ef41a060a631b9449266171637a89c4cc232453620a28984cc32b418c63f1985068bc6650220d129b8cc20ac189127198656828344f020d1b118cc7e2c2d353d198b7a820725a330c510af2825a24a331ef904fc8578c2ea131198b65820ec4ce21632970cc239415e536199d0c8f12454e13a198f198278c484229a104d94f0662cd6165b1210877e248330b8b12744e06617160ada940cc20ec3c760b8b04a5830ac10562ee893f4c200411920a810458832c42f921fc90afb87fdc551139e98f818320c4922163290f4cd4c451622ee99198831226dd31fbd0f8182c0c2c663a91068948ba614661743041d82e2c19b524e98b55822e271d31f930b198c24414d920e986008d98417761dbb0f2087e442e6208fb0b7d87aec3f760a1704b38e98272d31fcb0b25856ac197121698fc587aac19712e699b3082bb4177609a69d34c23e411712a6985dd85e9a64d30cd10f20489a63b761e409e34c2e2c2d552c698ff88274a68d31fcb04158592c129615ab0f1d89ea27f530b8b0ee54bea6141208489bd4c5aac197127a98b198220c19712ba98400822842d421ef89ed4c7c8413f12da98fde833f448420b4304fc4a6a63c2a09e30b0982b6c13b60b8b0b25830ac1036233106aa48aa63c660bab0fd582e2c2c960adb0b9d893426153166d0b29482a63c661f7305728dca62c660ab9041d82e2c175533298b98825a419f615bb06834d4a62f2609b29294c2aa412a208070598884a63d7608fa9f14cc58419f5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230104d94a68e177a31a38aee8a78243470cc9049982aa417d20d3d0f18825cc3dba1e509151c78cc191634209651c24ec16760b8b062585aac47220959065c4fc8e19922be104994dc8e187a162c9391cf40c2df53b238b988f8a42e99332385c98e6d246472d810f068b48e177617c69a91c200442063923847083584482a2b8904c04f88e118e0ac70b6387aec3f760c7b040385bec1ace26809611c28f412e5342384b18344a4847361105de4e08e12c61edb06894c08e153a17489011c2e2c1896093b0f6d826cc77871e6306894af0e3fba1dbc99e1c7d244787341116c04f70e18020cc90b5d8201c73871e4105c882aa2638716bb0f5d8291a7d870cd105984bb0e12721ef50b3049b0e18020cc90b98823ec19f616fb0f5d856ec3f7616bb040382c1c142e0d0705638259c3c822a0116a182aa4162a1e0918644b50e1992093305b88b90c3cd215dd0fea85c5412e52e438499825a43b7a17e514f04a90e2bba09729921c2a0c2eb61f5b05c587e2c127616db12684a10e695a1fbc9821c34641aa9204385ce82674187d2f8384648786414320a289dc1c24f417792b8385dd8820267071dfb0f5d8791a7b070cc90b5d876ec3d760bbb047d8b40263073b410ba44860e10021fbd0f19859ac2cb60cfd121087a8c7b521df89e41c7ef43c660ca305518584a71071f930f364a20e3eb20cb89841c5b741551208384e9877642d892f039c088344a6e071e9d0fda8783276071e410b5d87aec12f60a109e81c7eec12cd2d038ee3878326a0709dd12884940e187a0c9d05ba88a645b0121038400823243f7a1e33124e82064123209950fca8586418322e9d103e832043c220911068882c442fae0a010480892c47dfa35fd063e8340c10c634d89afec78cc78320b8b041d858cc16e636189f7ec8ec461fa3c1905c5832ac2d56086b056d820ec14f216130b198e8642f263f64987ec78cc54fa0b8b04e5859ac12761ef904d98bec42c6639b5061d828ec3f160c4b0f6587b6c1a26367d0eec828226cfb1f890b468eee457312a7d8fde87ffc15360c5b041d858cc1b261f930f81823742c99207d8fde88cc418560a2b0b15878ac12560b8b0fc58312c2c96094b06a585b2c3b9616ab04358246c15360adb041d87d2c3cd6095b0fd587cec146616330fa98264c417a0a7d1f38482f610021fbd0f198f8f419460b7304d98234c13c62e41067e85c045a421df90f9685d42627b0bbd0b1e82aa27c7b08010fde878cc3ffe29a90b098344c154608e30af1890842e5a09b3041a830d4146a163505ab879dc2d9e161f0baf8337c3dbe1ddf0f0085c041ae60b930bb985e4c101a175104af835c46402165f0f4e87e24111a164d0ef88364474d228dc9c6ec78f4177928dd860087be410f215d90562859642dde1ea5122e827c43de2265d05128251c1a8e15bb05dd826ec184e1e410f8687dd46d31265d8664824cc162a1715112ec2aa412e61e07063d8345a48bb09331dce8289416aa17150ba2825cc148e279d8f5d8285a773b1e4704a38351c3d7615bb05dd8291c2c2e36610ba28a8042dba0ad518f04ba7610021fbd06cc82e643d2e0b011fa488cc42bc625a105154927610021fbd1b8e858041602097d0bbe8dfd26e3b1fbd0f198a7b45fda321d1d7682a8c3d460a7d06be8584c419a0adb0f6d82e2c189617cb0424831241762298c990ec200411920911068885f5c140209011bfc8dfd42dc626911e244bfb6100208c90fde878cc19463aed048883444140209011bfc8d9246fe929ed840087ef4186a1e010b80879f416fa2f149d76c20044962084906248a9b4176237f9106685b8c57120981065082a842e4222e904698d9b45ada0b8b0b358a5b42bf12d6d8f19820ec2c660b7314c24a5b63c660bab049d82ae45cdb1e6304d94d9b62c26266d8f6d8312c47212a6d8400878cc7f9a30ad1ad68aa54535209b31d468364c712a1f4105608f6341756165b055c890842cf216131220831aa6b5b0801046487ef44152222914848bfc445520a29185c82ae42fe209810adc85b0451b234ad9d0c833f42c2638190b2d4c2b63c663c991a96823cc177234b105d582e2c2bd6083b0f7285e142c65352d846487ef43c662a9511e682e2c18560bab0b358596c15760a29055c833f4484216150fb4833a43cc60bf904d98350c2c153fcd9aa68a734552a23cd05c58a63410c63f4c91e6c78cc17d6083b06aa858cc3c2a323094e6c20043f7a1e3304798fd3417161ddb041d858cc2f0a0d030b298e86418e220cd15c48f1242e4209809066c823448293f4d846487ef43c660c2b049d8a634145209b3063e87da462e1354d8400823243f7a2f8d1114828a417e21f690bf888ec4489a0b8b06c58a63413020c7d0b608d762489b1e33041d8f424146616330fb988d625f1b1e33154a8a6a413663a8d06c98a6347b1b0b8b05f58f4241aaa16151c4c4a63611920c2b0b358596c145224210b0a8ffc2751b1633041d830ec14760b8b0fc58312c18560cbb0ff58b5241aa9208d840087ef43c660b010b808d83419460aa30f998584c15b61edb05c58312c2fb617cb051d8212458d20a329b06c20043f7a0cfd12588596c3cb6084905c587e2c19421ff10b90820ec3cd61fdb11808f3226feb08010fde8f2d4186a29f5120a836641732162f176a8d75476e929f58400823243f7a1e330440824441a2217d70b64833f4496231710b2d8256c18920b8b062585b2c10760b3b0b19826cc18da2c149dbac200411921fbd0f198905413320d9905cc858bc5daa0ac9101a8785470ea22750b1982dcc1366320914c2489d63c66083b163ac2e2c68eb093b123ac598c136538759ff0878cc4b6a28190624858cc3b960bcb05c587e2c12760a1b04d982e4c195a09b492dac7ec4556939b58f19858cc10760c3b05c587e2c12760cbb0579826ca556b0cad04da885a414353cb58400823243f7a2f150f40826641b320b990f4b858bc5daa0ac91aea880d43c2a0815124c878cc1396089b049d826cc4c6a16330f1d8252c1056) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e5062287dac11d60b8b0fc5830ac2dd617db061d828a4186616a918f082eec2ff617490ef88274c102a16c4909dce9ac6ed6321b134d8f0ec3db60c4b04d588faa447709e317904f0ee11920cc90f198244c1a262e4104718bb2c149e2f9b13d582e2c11960d2b054e8d16c1552080706038281c2c0e1ebb0add82eec3f761dfb0f438299c164e1dbb0b438589c2e921f490f5c876c42cc609b31dd0834ec3e76088d0fc58252c3e1a1e6b04958cc0414522f8304a885f446cb61ead0f7087b3a42b71e4f045287d941089365b860085ef4125a0d5d063085ea43c820b6512794d16e11921e330b54828a41256094b0f9d891d25f371e330b4a87a54132a16f9163a878cc11961f6b041d8774477420b730b1983114183a1e4f04f28c1aa4d3708c906648fc6c155216a90514830ac14560b8b0fc585aac3e961e6b1e554fc6e3c660a0705dd8efac1716174b0b35824ec4a321e95040a878541a9e09b3150d8b6ac3c9e2081060e82674419615ce950dc598c1a25321b8664858546fd60aa9040387aec11f615ad0598825443df227eb0b354dfae7bd627eb85c58efae2d5623ea95f5c5bec7a0617bc91f5c2a942e713deb8f19824cc2cd6093b1980827e412a208e304f1826cc2b5a0d730598823ec2df61ebb0fdd8209c1a4e0a1704b3825cc3c7a0d2d0ede827743e19376b86648a804142e1e17068b87aec17760c7b047d876ec3c0e0aa918b5c30042b5a0b310b988334417221e409d35c33241ad2162919558307477562a01050b87aec3bf6360a9835c7f94102a1fd506a78ae0c198d27ab9a3a878ca775716d1049e856b41662272305de4b6ae3c660adb0b6d82e2c3f16174b0b35824ec11d625190b4a878546a520c449955cd4ac6956372a9e55c94643d2a17389a55c5b442b5a0b311ec182bec177617fb054e888aa6e573a4b04ce85b44127a15ad1de58cf0c19e2318a9a95c300454020a170f0b87aec17761dfb0edd82a742e921f491115858244855222b860085d243e9216091580490ae78823a4a9c15c78cc114a1f650b19828cc1aaa17930405826ca77970cc90499827a4192a17490efd85fec3d760bbb050b8799c43970973056e856f25d9708c90f198798c1366093b0f9d82e2c1296086b0495828a415220ce50fdc4c32e14860cfc9065c78cc15b61edb05c58312c12760a3b1548826ca46971fbd06c58792c1716094b048d82b6c16b617f5068982c0c19f9364b856d8e6c42bf13a4b8400823243f7a09990bcc822dc2e9e0bcf0f278573c114a0c530b19820ec18760b8b0fc5830ac11d60a290b38859125b17083b1a28828ea4b170b3106028a62e54c208fa98c5c3004166208fb0f5d85aec160e1e410b0487fa265170a9d1c858d22c19aa210a9a45cdfcc57e61eb91279858f412123b4106a44bc2e199231e105dd85fec2e9215e904f482ef43faa0d67063d85b1a721716d511054a42e158e1fbb0b7d4842e63c20bbb0bfd8d82e121217489305c21f4161a3cf30b418780a441715d515008285c122e1ebb0fdd877ec3d0e16870fa487ae449e537f384c3856ec2cce3b8295f9c300419920933054385a1c3d761fbb0efd8299c122e0bbd0bde857a41a7a0d4904b9820842f8209f30bbc4f3ce10fa1e0d066182c3249e72eb306004e3ce19920a17068b87aec18f61dfb04838781c1552165105b8825a4157a1f4896b9c26cc13c61df892b9c33242d761dbb0f5d82eec3bf60a67050387d24412617bc9539c332410fa09330ff1856cc2e161dbd0b348277412f20b791fd9c7e0c2ec52fb38bc885cc26f671f491a088d98277671dfb0bfd8ed043d760bbb050b8ba4a6b670c0105ce87d242e920bbd06108face3dda1e0c9759c5f04104209789359c24cc100e0c070f5d856ec118e0a670fa387f54177a170b054a4c2ce199216bb0edd87aec177608fb050385cc410a20aa89199c332412661dbb129c82eec147a0a070f0b8d98454860aa89719ce48c10013633840082b8473253a338b828293a54670a33041d82e2c1ad616eb0f8287b12486717050bcb4e0ce3f7a1e330b8987c4c17fe17ef0b458348c154a08150eec830cc7e22369296e9c5c143d6d35d39f8985b124ba70cc90edd82eec140e1e1710c982aa25da7080104b087d8413013ad396718e78a55a727e106894cb4e12c60a789169c2c8c3fe93cd38615858ac17160c4b0b558256c73c60cb89069c798c10f13f53920c8362a5ea70ae3067e4dd4e167622a293a9c790c12253b538fde8362c10961e4b05c58312c129616ab056d82cec16b60cb911518b94e19fa170306894994e1b16084b0f2582e2c1896094b056d82cec16b622a310084a14e1ae20d889829c2324117223130b5585fc4171631929dc9c33e457270d59043c4ce4e11921e3304d9828a43cc60991053c4e64e2ec2098094c9c35642e7131938615828a243270933129c8ba4e634636609b49c7ef43c661f13044987b1265270cc90b5d876ec3d760bbb0efd8281c6cc21f491049c31a415513f138b7587bac17161f8b0b558796c73c608b89189c22e478d20d6b0b7587c142d8939138f198362c10960b8b062582fac15b6162b059d88cc445462c129109ce04c10013c138b508260258270d550b0982b9471a1381386c58860c130130138615858ac17160c4b0b558212c57c53be38ad58af8e117208010fde85f6452420cfd14418260273c71fbd06118de8a63c708010fde8358411c209811ffc8792c18461e231171c252c79c70b5b067e4b38e12960b5a9a71c27842e6d24e38f198596c12b60b8b062582b6c16762e4117368c18276c72921065c8cd8e12b2098091b1c5c0c19f93d638fea8231c158e1ebb0fdd8f70c2df6173090b1c2c0c7cc71643067e4b98e156a09809b31c7ef42c460823067e4a98e6412091a9931c2e2c1855226384b9828f42b792c63849985aec3b761ebb05dd82c5c3c2e39949fd1c5eb43bd92fa3861e856f26f471e23067e49e8e3c8216d90ba24ae8e142e097299d1c785c12e61e671c6e4b68e109609809ad1c59ac1276) (ReplayFast.packedGroup 6 0x3daf85de89a84100d35af9cd7894ba4b5f3d2f04d94e6be3c6616ab0ad582e2c2c96093b0b1d89abe2c6624cf05194aabe3c66392f068285ce42d5609ab0ad582e2c1896164b0615824ec3fd6163b1198858cc14660cd31987826ca7a5f093b1697c2e2c2d56252f868285ce2725f1fbd0f1988f3c1a0a17390b55826ac2b560b8b06258592c2cb6093b0f6d858ec2c660a331be7826cc405f17f304698fec42c2537cf8fde878cc16e60d9318658584a479f16ef0f52859ba5b9f171d064e830fa4b9f0933050b87c5c5ded31cf8f19830ac2c56092b05c58312c1296083b05b587cec2c660a3304428933e2f2620169c67c8ccc2c7a25389867c5bec51c21fbb056e884426e9f1ebb176449d3e52a20cfc9da7c200411921fbd0519820ec18761e3b05c587e2c12960d8b06158596c19b608eb041583114108a08530bd8821c419fa0a2904c08338c17e217430590821227f1f0801046487ef43c66080b0ff98234c1aaa0cfd0fb28214c1452338704388260417e20849049085ba26d1f1fbd0b19828cc10a608d3067e48a3e142a0cd317c08905a691f08530569833f2711f15dd0ef94a23e3c660adb041d858cc146609930bf9877cc3f4616129987c7dcc102a0d549e87c25cc192a1fd49a87c78cc1856092b05c58252c15b6083b0f9d8d7c41225260f91e3831aa741f21770f194a83e14663a9104894883e49820bbc9e07c26cc1a761f3b0fc58252c5c52092b05144803e15ba17bc9ffbc8cc413120c2b15838211277ef1e330b35824ec6cf523f7849d8f7de7032091296fbc230c3c0535f78f6185f8a4bef1f15056887f5452160b3090fbc314c14e23386977bc7c2c12e536f784038781c3d760c7b05338345c48460932967bcbddc3c6534f78f1989edc52ee0d05102b85cb4416e2f779d1985ce42d561eab05c587e2c2cd6093b0635888ec13660ae510694a5de1a0a2677102b485de15b6083b068982dcc2c6526778600833242e5a17e10af0879042d761dbb0f5d82eec14ce0a070f0b82aa4540238871dc149ede18020cc90b148fcdc2daa0bd515008285c3c2e1ebb05dd877ec3b7626b7175bc5f842bc21e40935bc300441ce099d0b5e8573c67ce094905848790471e60a4f0482882de71ce3e869f9bcef5c2c0a2837102b878cc2e5a343705ce87b3c2d5a08ad1d198efac1716174b0b35824ec2e72223b18a4826cc3d560813057287e2c18d608789a1bc24cc65263bb310734a0de180220570b9685f842bc21e411c438974a77af32d70f028fa1c51ae0c0104998815c2e5a17e10af0879043b763357129c82eec2e163ad78f0b8ab5e54863660996bc8d5c49ae0a9d10cb83414452d24d786828fd5c51af0b9d0f67832b440ad3f57902b830042e5a17e10af088ccc3c813357932b8332246af0c010664877c416123e970b248341440ae172d1a2b85f843c8226578b5d876ec3d760bbb04638d98458af1e690fea4d15e3fca0d1506a785b14599216ea902bc5ce47f2f1e330b55826ac2b560b8b06258592c12761edb0b1d8244c4b2f0d130b19828cc2fe6323090cbc5cb46bcd3e978ad68a19a5d2f08c7066387aec177616bb0bfd8839a452f09330ba4877ec17f617fb0f5d856ec17760a170b8b8331c3cce3d170af287f544a2e089515504f45e3c9e38471bf38945e12661fd50ff2822541a2a097306a785774482e0b8b056d820ec1a2616330fd18264c3be524178f1985bac12761ec5100bc334c13653fe78635891041a2537e78664824cc3cd217e511314cf9e3b6217710f2782294570d35e79e7388a9c180231e105dd876ec2ff617490fa482c243c8208f10f2782294734d3ce78664858a4652623c310734e39e199225a70b148bd9a41cf0c011cb385d225ecf0c0118b38a804142e1e170f5d82eec3bf61dbb181182a7472cf1f4905b88ee1a62cf0cc904998a19c16120a9d0ba4877ec2ff61ebb05dd8285c198e36610f348577471c128678600824cc153a23330f2082dc43e9237b30efd8ed042bba1ebb051e8ae8a6b4f09d10b304969e454e27269cd3c300463c20bbb0edd85fec2e921f490ed88ce1c18a622410ae748a9e19922a01050b8345c3d760c7b0efd8781c15520d691a95830746c15272796e38e89c6a4e0a9d18f082eec2ff623809a93c2a74180231e105dd876ec2ff61e410fa4823c419e23a4a9d13c3004183a31e105dd876ec2ff617490fa4876c416121e410478833c43c9e15cf04528314c2c8a08eb11e3c7e2c3d56173896e3c33241ad20aa904038281c3d760bbb0f7d877ec3b8e0a670edd8bd1c183a17490fa482c24498d34c78bb687832498f0c010f20833c42b9e0a1d1ad987b3a5e8f0c0110238793c114a39470f2082a743e921db106788ae1c2b9d39478600836044702099d0ae7857c418a609490b19877c41a12083b06a782e2c182a16eb0b624e11e2f2635071ec3858ca408f0a9d060085d243e9208f11dc3c2c243c812b8786298ce1e2c6616451ec3c30ec3f1608ea9ac3c300419920b310b988234415a239c29f43c84ec2e5a230715008285c3c2e1ebb05dd823ec3bf61dbb18438e21e173a0cad0f674c21e2e921f491f83c3004166217310bd08ec1e2f821e409583c2e2c3ed53307848482aa2460f260706b485854520d3507845285e4c11ca0c449483c332477d60b8b0b358f7ac4a5233009303c23243c6639fb060e82e74133a1ecf0ae785ab4115a3beb05c585d2c1856166b049d828a44476251918a4826cc2d2a1e95040985d74664539fb8464878cc4cf6257b051485aa463c20bbb0bfd85d243e921df10ed88ddec1366223b0b35825ac17160c4b0fb5827ac7af5377b849d834ec17161f8b0fb587bac7af7252106a78820442b5257b8f19828ac12561f8b04a5879ac3e76367b911d826ca4cf71e3306998f2ec3c9e2c7b0bb88cf0a58f70cc918f082eec3b7617fb1040888ac2e921f4906a782aa43be20af10b9282054100e26b30ae785b143d760b6504f282e4c2dd60a67052782e2c2f7a1e63045d8357415e53cbb8464822942f26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4be1afb08244ae7c3168b10658344ac7c325f70fea8f58c158e08d10fdd9c982ebc30d8306a255786142e0d170f5d831ec11f60a670f0389a02e3c30b8b06258596c3db60d1304898318c5ea54ee18f4e876faedc30a8f0f4e85a3acdc31fbd051187f0c19f95ae1a98085cdad5c30a170f0b8345c3d760bbb063d823ec3b761e071ac3533863da20b31047d87aec142e50e0bc70c299c2f7958e1846485a54142a09153730543861266097305f195a82fec317e51c4757d863f7a1e3339b0826cc12760b3b05c58312c1076095b1865828cae6c31fbd0f198338c2fe60cfd2dd0828cadac336330bac832e2eac30b5904c05558617560ab91dfb515863c66166b049d826cc13c61e150efc545861192233106aa820542c2a6e618442828a42f620a44ab30c5ef4177a0add14f05e98612ce42610fdd83344e4c316fb059854986187a171d05de5098614ce09670f5d87eec2df60b310b9885b447b85446186348afac2e61586186649a1863ee20aa9040387aec7e460a6710075fe8611a609b2afd0cc90c3c656fa18f5d87e9c14ce2bc2abd0c2d9c3d760ce6a3d0c229414657ba19ad1878cab74320910b2d5ae863f7a093b059d82e2c18960adb04ad88d8c2c256da186008cf0c5b020bbb12c0836042f8226c2acd0c3324142e1e17068b87aec17760c7b047d876ec3c0e4ea185988c5ac4a0156a18f68824cc16620c3d047d85bec3d761fbb06938285c3e2e096705968a80412e60bbd0b76822543e1544a18464878cc18ca0884b450c232416d22b08b850c56ec2c2d50a18fde820ac5162094b0521878ec14654f218fde878cc1366093b069d82e2c3f16083b0f7587f6c1466208306a18d322fa431fbd2290828cc10760b8b0b2d8816419f945218fde878cc3ea617f3331082e2c1b360adb0eed8244c2c260d030b299d8861b1a1e8d0b365988618021fbd043e8596c19fa09e1048187e4c1aee2dcf0bbb876b45b0238cf05dd85f1c2ece1e03047a8dc0c3c82088912815c0863f7a1e330ee585f2c10560b8b06258252c2cb61edb0f1d880bc14657bc18fde85d54517e15d92540820d412ae0a770b6785b7c16fa6ec104ca87e542caa09190b0c830644662162b062582dac3bb223cf04428ffdc40f96ec18f19877642dde23cf0f5283414cf020c530bc98257c928278c10f0a826cc12760b3b05c58312c3ed60b6b188085ec4552978c18464878cc1aaa0beb0bf587fac10360b8b0fc58312c2c960c2b0595835ac127608eb04d5828ec13b6088504d98211449020a33172085a242f621e6104f087fcc2e5a0a290b2f85ba4193a5680a4a0c23243c6616950fb285e14446a3c0f0f30827842cbe1e9d0ed68b60417761dbb06238351c2f8e0c8504648278ce08217890ef8858943ea60a33041d82e2c18560abb0514833a42c1570418600820ac12961e3b051987d4c2c4a0b7504448dc0c3c8167818f19858cc10760c3b0b1d82e2c3f16164b05d5859ac1ad6093b0475856ac110a0c451240887dc6a0e16950bb28798413c2095f04d982ae42cbe1e9d04f1876b43bf2568184a882cc48d0316fb061e87eec12ce0bbca540d64042c66083b061d828ec3c760b8b0fc58312c12960c2b0b35835ac127608eb0f6d820acc1020d051e4158206100208c90f1987764ba0253010442834144ffe09110688887fc188a35070b4a8b5caa60308010464822c419621788ae80c7e54ca022ebf3a80c2edc3d4a15b6b280c221446620c4510ff56406100208c906829b00411620cb10558857dcac0215b70f5287764176d56018f1985e4c557e08450fca85e243b96082b05c58252c2cb6093b0f1d8f5bad80308010eec96004790633bf0f6d8348456b1580184008bbfc43fe27ff1198858ac79a60c4b0690823845b4527ff840088ffc1a420ca11c1a48ffe4bfe0b8b0b558b8cc490125ff84008362c130208e11b8e487fe18ae1ea5042b4bbfe10021fbd043e8314c2f260853169f892043cc20d210470827845cfe0c430f21888245712091304c085cb4132e0d57066b87d5c3d3a3e8105dd85f1c2ece1e030bda8f9fe16ea1e0c973fc200411921fbd0f19833f412b60b5b06258252c16761e4b04d98260474321e1504888344454e137bf8fde878cc2cb6093b13a74cefe100217d71e4182b6c3db60b8b06258362c135609810470892025d7f08010464822c415620844955fc78cc3ed608eb05c587e2c2cb6093b061d8f5ba517f080104648cf7c2d020cb10558857dc707e0d05171f8bf7c4a5e2d3f8f1985aac2b560b8b0b258596c1276163b1eb74b8fe708e392f0b9c85aac13560b8b062585bac2cb61edb1be785712707f16330b1d8592c2b56252e9fefc214c670d2fdf9c9785ce4451e16ab19048950267bf08010f198a97c190217d719af834142e7216ab04d5856ac17160c4b0b258596c12761edb0b1d858cc146637cf100b4937e11ba38df84da8213251bf1fbd049d82cec17160c4b041d8256c2c66348f05194cd7e3c66392f068285ce42d5615ab05c58592c1ad6165b049d858ec110a368f1c23826ca54bf2c5f068285ce46fc23c82962fc23243c662aaf1ad78fc7c1a0a17390b55826ac2b563f9705c58312c2c96172d0615835ac12761feb0fe5858ec466208850b19828cc705638470fa9828a41366091506aa85e14189217890656879843be225030b2f4fc7e3c66311f1198830ac2c56092b18e782e2c1896094b1c23820ec12b61f3b1eb74c47e100208c90fde878cc69de1633041d830ec14761e3b05c587e2c1896094b06c5830ac16560d6b0b2d824ec11d61feb0f6d820ac110a384706228ce1c136617950b4a87d9410e23f8f05148260417e208490590824842dd20c0b11748f6042c2534ef8f1985e4c10a62d6f0442835ac16d6176b05c58312c2c96083b059d8356c7adf368f04d94b5be11921fbd0f198bebc1466083b0f1d82e2c12960c2b0b2d824ec1576082b067e826cc19c63b4f0b4a87d942f0a160b0514833a42f112faf8fde8cebc11a60cfd16978596a675f25af0f1948ebe1552) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a0905c58592c2cb6163b3ce4833f29f9308010fde92f2412ea16433504965245cc60a0ca5e4c7ef419fa165b05c582b6c1076091336e4dd7249b9377090f195d726154a5f60aae4df3246c666388a2e4dc724c09179c986718290c13660b9304195c72610021fbd0efa82c8413020d4105a091b2419fa16750b86831328d931f9305415eb26155e1dbf2864832d4c9920a0d06318d8ccf9930d8b042582e2c18960adb1ba98344ac993091b058d82e2c1896093b0f6d88a8c4c8150c98fde90524b6920cfd0b2d82d6c1716094b048d8792c6c667b498b9a82832b69308010fde925242c8609753504830f4b2920981055a828347ba20c4f054e915262b5a7a6105de565261b1653090425525262cc617350bfa9c1c4d41141498fde989244546093b059d82e2c1896091b056d8212c12b61e13067e8590ca49336330606589263f7a0d13056d85b6c3db60b8b0fc58312c1b16089b0b2d85a6c16360cfd33c490124c09317350bfa5012610021df504ba859d41302170d2bc4c35041899678984008bc0c7e32097517315ae263f5a4c09294496824c7131fbd0b458344c5e063f19056d85b6c3db60b8b0fc58312c1b160bab0b358596c18d60a3b2f4487cd419f95e89840087ef412ea094304c0828cc19821ec10f4a82e542cf20ab9343854a26ba125a090b4591224b9131fbd043182c0c1a060a0d2ed89a82289131fbd0f19833f42cb6095b05c58312c15b61ddb041d82cec122647093b84c34cc741e172537d851c263c6609b32fb085fcc114a1653041954c2617160c4b056d82cecf8115d098fde878cc18fa590906718590c181a2c75048d564263f7a1e3335048303412865a090b458244c2db61edb2704c7e2c18960bdb051d820cc8f4249b0ad04c2abcb8116a09848d82c6c17160c4b049d87b6cf81322a30489570262b5a7a61293053026c8e267710557877fc2ffe5009115182cec1896084b34785402693e26bf122788344affe308010f19859d42fea174104c0824841a4209cd0ff985d0ad7e31fbd26f8831f474320913056d82e2c1b163dd13d58537c63f7a0c6304b1833f416b6094b0f258f744aee149f1aa788598c10021fbd0f198344c15b616db0f6d82e2c3f160c4b06c58596c2d361f5b058d833f43e6a17f50590826041a820b410f2685dcc150554f18b718244c89e30adb05c58362cd1e33dd10627826742b5a3e8119e182eec3ee21dbb0bfd8c33c96a157718ad6900c2cee3168b35b88ae246c655b71910492f82d6e31fbd0f19949c49ce20d3326b89f5c619fa5f611efb8596a9ae308010fde8dba4dce20d030b19820ec2c7650b105c58592c2c36171b0bfa979c616420d74b738cbfc46c654e718fde878cc13663a0f05c58596c6f7e0cfd0b198ea44428152718fde824ec16760b8b062582b6c1076095b10388344ac8e30ca50552986c2f0e33e811a0885d22d0e31fbd063e8b6a2e0e31fbd0f198590c19c617f51531826cadf631fbd0f1994ec419fa1e5b04ad87e2c18961fdb059d8274cd36153b18fde8218c1a0623590419576c63c66091b0b8d82e2c2c96093b0b1d826cc2fe60832b4d8cc8c4106549b185b98594ae3631fbd063e835d2c3630aaf0eff85ffc189e099d0ad69b684f7c2081f0492833baf56309630ad696342d5630ae30f71952c2e5630801048982b6c17160d8b0f4d82604124216ccba58c5fcc13a554b1b998826cac9630ca505528313af1631fbd05068858c181948b18b5285c94161d50b1841d828ec17160c4b0b2d824ec3db64631048955cc618020807050387aec17761dfb0edd8a902e6631fbd049d82cec17160c4b056d8256c40214d318b92828caea63087d04998324c2d2608ecbc98c300410fa1fe30f208780c190a1f23371882a5412720c24b718c78e42cc217f905e1558c619fa0ce30489518c63f7a1e330f7182b8c13662141067e548c610720cfcb118cd98415ba0972be18c318412595c318600876ec2ff617490fa48582478814431950d826caf0633b810fa4560c619921fa90b3487d242f7a3e610bfd500c6b1a215d50baa833543bfe093305578313c10de083f0bff83694f5a265d1042885cc411f616fb0f5d87eec142e0967054e97342cba349d10f248f60c8e2269d190948bb2293a30cc91f4082eec3b7609fb0bfd9334418020b3117d9879042be217a106a45eb46133a3e8105dd876ecc5a230cf238858b4610a21f710b6e8cca2b9a329a30bde5b3463e1a1e2ca668c23ec2df61ebb0fdd8201c12ce220eac68c77fc2ffe79510557820fce6a22a010627876fc142e1e1704ce87aec177633c3047d877ec3b764b519f8385d22e6a30c4f0437876fc133a2d8119e182eeca2a21dbb0bfd94844d62145518f7482aa2f2a31fad328882abc189e083f20a85454619921fa922305054610de0c0106649714454020a170f0b8345c3d760bbb063d823ec3b761e07059885cc45f6608511c8057146f72208510b98823ec19f616fb0f5d856ec3f760a87050b8261c13ce0ac704b387f54ef2215dd054e85ef2ef2309332b48825cc3d722a72bdc8c30041992093336489ea441662173117d982944e322097332c887f54afc208c6b2c8c332412661de90b8582aa4df420806b8c8c3324142e0d170f5d831ec118e1e070fea877a41551569184999ab8452c263e0bd48c3324126608fb0b7d87aec3f760807050b82b1c7a1e0aa8b648c332410fa09330ff1856cc111a3d832388823ec3d76080704138349c3bce0aa90f86897dc127a16d106968d7dc3c594711860082cc45f663268b588c33245b0233c3178582eec155230b30bfd8201c2e9275118f5d823ec7e0d65118b6a82d54155e0c4f0437820fc17ca1de50664824cce4221731047d87aec100e0a170554825cc1a7a4ce10b688ca2c63157211852891042a4230cc919e185d2410d23f07049985bec51c21fbb0af98844288230cc9049996684f4c209730f1e876f43fba1fa7043387aec2b760807067d8d402afc31ebb33f0c5aec100e3900bdf0c2bc4133a33c2b5f0cba4415b5) (ReplayFast.packedGroup 6 0x7104a482c799c2f7971058bff91de43fde17090ba4877ec3d760da7061e85fb2ac0b0b9d24cc85cfa8c0b6805250287ffc153a0bbea502c7ffc153a16ff0fde87ffcf4320a4304a19a8242d3a089d0f1f98124157d78058fff82a742f7d68058664824cc3ffe5bf9052e859742f7e15bd0f3382eec2ff617493dfc85c242bdd7bf9a3bc85dfab7f30c01043e878cc3ffe5ef9042c82964132e1fcf05179e5e4c3f20b4f23bc9c9e413660d73303c96de4139d71f9851483054510161f98b8485d2467060c24af7cc33243c6609330fff9f564177e16ff23bc877bc2e1217490efd85fec3d760bbb040382c1c108e1e47050b8331cf43208d304d9835cc12e61715041287f54190a15e5055487cf42da22320a7bcc2dfc93321f3eabbcc57743d5a3660a3bcc5c94db717b798b8485d22b6f31fbd3ddc8290c12866a09292458de612660cc70f338785c3faa21610ade5d5e610020ae1050687b04197179798fde8792cb292094b05218f38aa2f31f493f3c85d2282f31e09283c5f9e618020cc90584921e29cf350790f205d9e63f7a093b059d82e2c18960adb04ad8c32c122572798b699eee2a4f31dad16c0589e618020cc9050b8785c1a2e1ebb05dd831ec3bf61dbb0f0387d242e9248798f2082424a0f30b710554581e6199209330ed68cf0cabc2787128a8825cc12120a3d11d75eee63f7a1e33067e98ee42cb617f31efb58ee63f7a0cfd0f69895643cb56db98400823243f7a1e330fff82b4c19fa7cd90b2d82d6c2f3a1f9d042e831742dae1fcf05df821fc3cfe09c9059982a741716094b06a585b2c2d560c1b054d8366c3bb6083b0f25858cce67209810f1097ce41ade16530f38859b42e6a0c0116cc8e33c560233c2af9cc314cc8716f39866485aec3b761ebb05dd877ec140e1f490ba487dc4660d73398400950e416b21ec105608c2a2ba7308c90fde878cc3c4a09a506d2900e419fa165b0f2d82d6c17161f8b04a58352c2d560c1b054d82b6c10761fdb0f258244c2fe61ed33e6c858cc3f3a0c5d0b6b827241ade09ef0629990e416b254398eec85ce2c873080104c087f642e7208b90f2c8bb4c6c660d911c6f500e610021fbd05218350c12260adb0f6d82e2c18960d8b05d5859ac127609ab051d9e7641a6e0cef0b9c822e416b21e5904c082ae4124215f8bcecc78cc15a608d30b19827bc6a520c6eb0ecc200411921fff0458832c43f920cb7067b87bdc3bee080f06809bd641aee0c9d316c54b6616725d58b16cdf564b9b22a00be6cd09643c655cd98f5696682d9b31dad05dd8fa02e9b3087d05ba830f43c1a0d0d05de8260c14ce1e03286cc7aec16cd60d98fba8790281b31ead3facc30f4b6b15f59863087902deb355590b0753d662e6e34e30fc455d66178a1e950ae251d661b4e7b598f5d877eab6b33daf0664830f463060b0904848a19c15517d59861e91522bab30b250b625b5663d2a09952d705d566194a1736aaacd716486321fbd0f19833f42cb6095b05c58312c12360adb0eed820ec167609132c0c82294b4b208330bf9891d2b4b31e3305b9826cc2ca61ee313909812284b3756906999aa62b8b31fbd068982b6c3db60b8b06258596c2f960a3b067e9be643c4a0a330b1996dc415a617933a805be66db322a010f0b82eecb73217370b528d9c2b7330aa50519858ccb6e20ad30bc982edc2b6e0a9d10405b666154a1fbd0f19831f4b6e20d330b319cf84b8121776a4ccc7ef4c9320a5704cf8297c2d160aa53b4c831f4953176998f199d5a41a666a99063199dc4c7116a99beb887ef295330aa52db88598c3f7a0d130f6d8312c14760a3304a199dc45e0564998400823243f7a42190f0882444162217d70480834dc2d165d19063e90c641a2616db0f6d87e2c1896169b051d82a943c665b711c30858ca86330aa50b3196dc2ba331fbd230c8344c15b61edb05c58312c2c361e9b0b2d82c6c14760cfd0552878cc6dd27569051985fd42fe61ff30f66835d28c330c633d0cc7ef419fa165b05c582b6c12260aa52c0c50866f8d209df0aef85f7c107e168b2e7496fa4afd268191b1956066741e5f60b40cc20043f7a178b0f2588d2c3f16094b05908786c16b671b1067e55fa6c71242292e44910a489115be98fde831f487d263892114910a4925143e9b8f48d8cc3f7a1e3306c58212cb2920b8b06258290c19c6083b059d9a6c2e3d37cc906898f74415b616db0f6d8323c17161f8b0625856b41136165b0b4d87d6c163645c906af99dc4f7c208a50f37573a610021e3328589f5a415c6167535049652412260c0d0bfa82b6c2db64ca922d485d0417161f8b04c087a6c19b6093b065d83484ffe2174333b88323413661fd305ca82bcafad35169245487b8caad23632bab4d49c49ce155698f198362c10967cc905c58312c9b927169859d826caa2d34e690f7198e24df6242290b92939c29cd308010fde9a824b292091305068303415b61e7505c5826042cb616b5067e5f1a63f7a1e3337548328c154616a30f51835f42bfe1e130b4582b6c2db61edb05c587e2c18960d8b0b358586c2d3609ab058d976a4141a0c0d040098ea4114216a10afc58ea6100209810f6089202bb53080134d4916a43bea0b212bc4826028b5308010bfa85d04e56169a9840097aa42fea174104c0824841a4215f8af54d79c410016ea9b5c49eb242d1655c9299492aa416760c4b04258d8ca955368a90fde878cc91520a430671826cc16e65b28a654c20042cea0ae3350485fd42e820a8d39585a2a6e15248a9aca48d8cae1531fbd0f1995ca4fe5140a9bd3085ef2fe531fbd067e8596c1716083b36e455ca610c60d0304d985fccb6530833041d92ca617160d8b1b1954ca63f7a5c892114910a492520cfd0b2d82e2c15b61ddb041d8244c8e120aa51d07524a63f7a1e333b149a82412260c0d0b6d87b6c12864e08bb14c7ef43c66164305218338c181a09b30b8d82dcc2c96163b0419508a612760b3b05c58312c12360adb04ad990a6f1620912a214c7ef43c664fc906068246c2e36))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c70f5385c5c15f61e670fe385b9c3c82097306b9932d4e52a1fff067f8337ca96a16fea65ac7ffce52a1f7eaa5ac7ffcf16a729506175e2d63ffe48b5394a8327a916b087d0fff98cd4e52a1e3f050e82afc3ee20bdd399a825a43c0609f50628831d415da09533c985ccd640a21e53057658cd611921fbd043e878cc3ffe15f5067a9fa54103a1fad0fb882f74107a0d1d04b485e6c3f36085b064882e2c3f160c4b0b2d824ec2d361edb361a87e7418ba0bbf2c1892d542e5a1e0305268310c7b016c358f19826cc187a1e050fff8b90413c6172d0b0998394a2ca0a630ed7580d618020cc9049987ffc161217090f20989e42d766f3904b987aec1ae608fb0efd8299c3e921771063487ea45f461f7f067f830bc193e0cdf05df85bfc157e1def0bb7828742e4a0c530f1f83414e9a96ed58fde821f43ffe0b3510288780c2ea60c4316318f4443f461daf0f2c85d94ea4a1e45067e8da443ed574d5b26a85cb42e6164d5a86a8318c2eb21eb5068991b247b3216daa86addd541866083b05c582dd4c2aa083d2cca5dd563c660cd33b3c826ca8eab1fbd0f1985c4c3e260c32a5aac21f440a2090d0f4185a0cfec17d558ae7828743d9d6d5585bf822fc143a0a3eaaaac2ffc137e0a1d059f5e55618be0b1f050e8247a92ab15ff049f828742d7d61558fde878cc2cb6093b055d833f413660ce30b0598394e4f2081ead2ac24cc1a160c010499961542e921dfb0bfd87aec177616bb06d38331c3c821fd50b858f462b0ab0c01066487ffc16121e410b5d9bce43d7663950efd8299c3dda1f490634856f42dfe0abf050e82dd43c7d7395855f828743c7d63958600824ccfd2a1ebb0efd8231c2e921fd5058485c2c3c82599584dd85eecde7215bb0fdd82e9c154e3fa2bf4ac30042d7608a706d3879042f5a0b090ff651a564ca61fbcbd4adca5412e55a958f20856f4952b26a10b5d5ca562bba2fa2a94ac20043f7a175905ac8a102b92b1ef51ad35b25616ce17670fb387aec17760c7b0efd8281c10f65178a44adc8944ae61fd5289295892812b0cad0f1f5fc5617160c4b0b2d824ec3db62120ab8ad05943e921dfb05fd85fec3d7615bb05dd8285c1a0e16470b8b82bec198e1fd50ff292454154a0caf2e725e45612c60d13287282932922b08010fde87ffca42a099906cc82e642f321e97045b85d3c179e0c2f0b1782cbc1602177d1a7b832baa42b1fff2e72947943efe0cff0f7b8327c19be0bbf068296054f02b172d34b2560563f7a09330fff9dd942ede7de504b9835cce24a0c7d1b749d5a4a7ca0bdd0f7982afc2e8a1f93063185964bf4153e584b48a23c192241e4bef2c7ffc17e617153ab4877bc15a6163915195179610fa09330ff182de412f209f31fd9547962b5a5124b0f2d90a41a2541e585c58226c100208c90fff8318c1a2648e50b6d82c442e1a1f8b285885a6c14b616330f2687e4c11b95ce58fff8583c18be0bff0b7f87f7ca24a172d0f0287ab49ef148e5868983134a1cb23190b6d583963f7a1e330b2d824ec15762709067e5dd963ffe1f7f067f87bdc193e0cdf0f029159410760a3b05c58312c2cb61edb06898244c18c62420aab2c5e4c10a67124a2b2c58cc146608532be25a5962e620b3106688f70aa2cb08510b9858596111a0a74a0b2c232419921fbd0fff876c416e21771063487dc43f524d250fbf833fc3bae1ef706178327c19be0bbf0b7f85dbc157e08a50629858cc10760c3b051d82e2c3f160c4b06c5830ac1ad616eb04cd8596c12760abb047582e6c3fd61edb051494c942e5a4ea5067e83414ab4a5da584728a4241b1a1e8d04b65569611921fbd0f1982914d1420885060a82b4c1aaa1dc50bb48790c2c26160b123a53a961206087d0f19824cc3ffe73250f1f9bc9411ca176504d9876bc17e61731047d833ec15f61ebb0add82eec16ce0a1704e387f9c2e2e17c70f01825cc2ea63cf31e88829d2de4b0801060087ffc3c8a0cd9046c826043b5e1e21185987902e64b0cb5369254c96864a0d05132050c961a0a2a1b389257496171a0d12b692c2eb43cd94d258ad694542ea4b0a830f228236c2c960aeabc92daac43c65592585ba83432d24b0a3b0b318ab4ae24b5b713e6c5449612661dfb0bfd8ed043d760bbb0b858285c55ad5625866487d2418d217bd053387aec100e5178b912c3324198e16c705dd831ec2ff60d673c1853096199208690f348decac84b0a750f06510968f424d310637560961992093d0f5682ef414ce1e670f5d82eec1a4e17fb069687ba42e9157c5843e824cc3ffe1f532e9c9d9e4868a080306018268c2f461673043f823fcfd8a0bef23bc877facb8b0cc90ba4877ec3d76080704538369c155217ad0b1e85fb2fd8b0a9d0eff9eb1493320d3f0b8485d24d9b217fabd62c7ef43c6608d50b6a9e86414860d4304698244c13661edb0b848312c2e9209ab051d877ec17f61ebb0add8211c3c8e09870b2382094190a534505d78798c154a73e10b1987afc13260af10ba2859642e71534586bc8596447d543458fff9b41411aa16d53382919142f3a1fcf05df8b804142e1e17068b82dfc3d760bbb063d91de43bf61e0704f782a74ac8b1f4923c285d228c8b0cc904999e5e4e88a165d0f2e9e0142efe47790af785c24d88b174923ac85fb2e88b0c01043e87ffcdf0a0859052c828bc54020aaf0b0b91de42b760b4f04a387f12df0b58853dc29de16850a2a00abc2c88ac2ee20aa8a3c2de21419917b858fff85bfc8ef21def3d0c8300410fa1e3304998310c11a609b30b84835cc2e921dfb05fd87aec2b7616bb04238791c114e0da705b38285c2c8e082505128780c12e60c850f0585fb4103a17ad05308354c15e227a2a142c285c3c2e0d170f5d82eec18f61dfb0edd8781ca2f17885a0bc89602b10b1fff384282a742dfd70858fde9e86414860943350482a743ffe1dd70b4e949243c7d6705843e824cc3ffe1e93057f85ffc8ef21fef054e85c242e92338304125b41610fa09330fff918142d260c730f3f82bfcac0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c5d8fde9d3b43cc20cad1fcb822e43c860b433cf65a1762e6e505d1a719fe72a0bb0d773a6c87984ff3b1f892fced42842c1d6f9d8664824cc140e1e670f0b8d984177a0add0b6e97fb2973b541d0b4c96274efda669d0f30946749d3a0cad32ce8583aab3b2753045c596763f7a1e3338928fe5c1a6608b9106589d4aa33b1fbd067e8596c1716091b2b4e93a761aee38cf340e55a76195a7b48b34edfd643f7a1ed506d2987642c1e15b70629858cc10760c3b05c587e2c2cb608eb05cd833f4bb4a0a44bc4ec57a41551589d8b9b98474fc3a1e611a71835dc2c1e671d06219d3642f8e771d85dd8799c7181671d8fde833f42cb6095b05c58312c10760b3b0b19828cc18a60b9312a097d8419a667ed05db8b74cfa41791d85868343411ea0cf50f01821d43c81611d84aa9107445457e1d8fde87e243b960bcb0be587f2c17161f8b06258592c2cb6093b05cd87b6c2b560cfd1151822e43c8616133b108244aa83b1eb53bf696072883b093b1fd496b82b03b501d0b075a07618020be1040887902a03b1f932bf6858ca803b09dd0f6e97fb65cc20aa8b7f6c356414c60a82bbf6c5a2c2c1d57ed98488e20acfdb0adb12ca51fb63cc60a78bdf6c780c10ea60d8b5f6c7f6413014bed8ef087f843c8153ed85ac85d6487db0981061c833f2bbdb08150eec975629bdb080106b082384130165ed8ed68f88a8bdb0d230fef5e7b6d4120c0cacf6c3324a5da46ed05548201c140e1ebb05dd823ec3bf61dbb0fa485d242b5a3f06a376c24242c7a174918c1877ec3d766b6ca976c3324b9da573105545f3b65a221edaae76d70c4177615ad18f05d3b654820c00aa76c20043f7a1e33061a828d4183e0b5f0b6f8597c2fea6a09048d82c6c2e360b8b06258592c12761edb0b1d8965ab6db15ad3fac5adb619920807058382aa410fa09090b1e85d24cb8a1dfb0f5d8229c1b4e08170bd682fb4138615cd0ff488c84b0d9616d8664876b4a4f233c33c3882eec3b7617fb1f839484411f62f0b1df05a9b618020cc90678970c43c820aa906308201c3c1a1ebb0bb69e382a8db0c01043e8790418c253ccac36c2c542fa5686d8664858a42d5273ad0b4597eb42b5a4bacafd6c7ffc2dfd6fad84039f9e29f5b08010fde9b5846c660cfd045c832e418727560a5d6d3094912973ad8664824cc3ffe73cd05aa821a42bca1de50bf2829a43e921dfb05fd85fec3ff61ebb0add82eec3f7616bb04538369c16ce0a17053d82bec3cce1fc704b982fccbc5a15f5215682414a95a1daea156de054f15a4cad32569a2b2995b1fff05df952b63b5a4c24b256c7ffc915a0c9ebc56c7ffc6fce0cfeb456dc2b4915b1ead26125c2b63ffe1f7f0f7b830bc19be1daf0bb7994b43f7a1fff0b7f82294fa5a45653ab4828ec18fa0c4b389287b6c77857d2d8fff82cf416ea0d1d2c9687eb42f59652d8f1985e6c4046085aac96c300410fa1ded05f68574c16121e03397a87902bc5b1fff1bf3833fc3bae1ef706178327c19be0bbf0ed785dbc3c7e0905065687ffc2dfe08a5059e82004180208c90fff8ca8469420a290b0a85cc42c620cd105e6879044b9e096304a087d4c3ba60d1304c0877bc15b60809051c8bc443b8973cdbee695c52a79b0d0d0f0690f3613060a74bee6c30043ffe6c9521429623416121709174b87f543fca42cd0fbf833fc185e0c9f066f82efc2dfe66cd0f2096534de727394b366c2dc43e921dfb0bfd87aec17760afb06829e054a19942cdbc6682dc43e9217fb05dd8799cc29a09333f0695932f19b09332d2a98ed412e615dd35da5433612661fff05b887d243bf617fb0f5d82eec2e8e08a706d382becca9a0a9505f98342c2e16564d0afa9d5341a3a1fad0bd69e532ea9b179b3f8a8216aca9b0b910f68858c2f29b0b750ef65653612665a5527da825ccc9ea63b4b0a6c7ab450cd414d84648ffe416a20a28b726c78cc13663a1911fb5593612667a8d044a85c2cb4aa094105b887d243bf60bfb0bfd87aec2b760bbb05438211c1b4e0d0704c38591c13ce0afb0f5c82a14a3ca1fff0fbf833fc3bae1ef706178327c19be0bbf0b7f878fc3bde0a1d0f0282afc1722163104b485cc412a215cd06ae877748bca172d0ef6876bc7ff20b6d04b1828e4168a0d130bb782b6c2db6176505c587e2cf7420cbb0bc982bcaf51b09330fff825ccc76a0b710fa482fec2ff615bb05dd8341c3cce72950b7f878fc9fea0a1d055f56236126617490efd82fec2ff61ffb0f5d856ec17761fbb0b5d859ec150e0b870ba38229c1b4e0817053d8341c130e1ea70b8b82bec198e1e670fe387f543fca5e0d20869ea54126615b30b8598de42fda16dd0bd65043612667e0d86859ea52bc1b0c01043e824cc3ffe1f7f067f830bc19be16ff3dfa878fc143a0abf0fb8920341a16097305ee825a4e66a1e0305e98270c152a0b9130ba87902901b093327fa85c2cb4aa081d05c8858c42b9a1730a7fac24cc12e663b505ee82e4412d17bf58afa977d4e7ea5a5531da5cfd616ea1fed0bd687ed473321e0caefac24cc1a160973327a82dc4f9ea17ad05c8825a413e60b750600821f417da72f50f0182f4c118616c30ae182a54121a0d0d0510877342ef216b904025cbd610fa08750b108360c12197cf5843e82f74e66a1fb50f01823d4a76964f58600821f49cea17490efd82fec3ff61ebb0add87eec2d76167b0ba38229c1b4e08170f5387f1c3c820cf53aba82fb42f5a1f7105ee9ccd43c060bd30ae19725415297575843e985d4152a0bd30be28780c2cc21dcd0f068260c1a196175843e8345413a217d30ae1859829ceb0c010664821f43ffe0b090b84857b43c821def0b5d826ecde7217250f5d856ec157e1dfb0f638771c2fce0c170fa485f4c3b621771063482bf41186176f04868314cddaa0a74a7dac3004162e17170f5d856ec2d760bfb19c05aed618020b0904f696a52a76b08c3048658ed618020933301a85d243bf60bfb0bfd87fec3d7615bb05dd87eec2d76167b04238791c2e8e0da704738285c1a0e) (ReplayFast.packedGroup 6 0x9e10fab8b604177617c7333e5d18e15ca47ed0f318ff9a88c709330544826941b4a0d37062b8215c10720ad33cd195784e7460b8b04e585bac19b6093b2951835cc12e61e3d22a45ce8e3c661fff054d8316c15b6083b0689910941866467d05fa82dccad4579a38f1987ffccd460b8b060d82a6c18b60adb041d8344c1866467d05b98937aad4708dd042659a8e139616eb066d824eca54617933492830caa5471e3304d98285419c650fcae51c7ef418fa090332515d28e2baa7784aa51d95f43e9164a38b4c9828c183a0d370b458318c154a23b13ab45828e18c67d232d918344c2db61f8b06359ec8c48664522a391d55f454017b2386ac831e2b647085511519148c1276243305c5821ac14f17d2390cc8a1843e6a0a9b247282e2c127622a2a291c21f45b020bbb0be385d9c3c0641233091c5a2c1a6d4123868985b6c3f16169b143087d5c79e60b3506265188e94460aa5069b5688e17761dbb23415288e3f7a48231151824ec16760b8b062585aac1536095b045c832e4b04617d9067e5608e3f7a17033e615208eb98666c30fde878ccfb866bc30b55826ac17160c4b0b2d824ec3db60cfd2ee18344ad78708b9069b87ef4f9b21e4306a18a83afb874dc33ce15770e12266dc38671891d29b8716633ae1d158417160adb1d0c8244af3870d130b6d87e2c1436169b05269239410da09b4bf61c30043c2e6ae105dd87f843bc22268b361c7ef418c60d130b6d87b6c3f160c4b0b4d826ac19727cc3864183132b9871fbd20a1831f4ce860b030b81832e42d5609ab0ed582e2c1896094b0b0d8596c12761edb0f8d8244c3fea463106ba59d0e1a2616db0fc585a6c50c16b438fde9f50c1a263f190f6d8320c56b17d438fde82c0c2e063ac905065d50e3f7a79430b218790c5ac179438fde8244cd4121edb06068312c16863510a0a1d91f4dc86704304895b90e3f7a1e330f218338c117216ab04d582e2c1896093b0f6d910c2a48767bd05de5890e3f7a1e330f218338c148608b90b55856ac1716164b049d858ec13660b7306195c10e15b60b8b0b2d9e00a80871ed10ffc5fe0ef1060801046497a0c3c220b110414828dc2d9261830fde87ffc15b616db0f6d82e2c3f160c4b0b2d8296c13560b1b067e822e416861ff53c8a85cd4cffa0ae5046e5860e1a2609130f318e862bd074c833541832e412b27a82ab41ce33cfeb24683975b83002f507096313368344ad50709ab06258e08ae5070801045c832e43fb23362be41c7ef415b64f0317485320e119217c90ffb8938cf0054483848e82ffaf10708c90fde878cc3f3a0c5d0b6b823dc2cfe5303067e8d08c9e070801056d87b6c17160c4b06c5826ac11720cb9061c8cd8aa60708010b2d82d6c1716094b0b5582a6c3c9608b9065c82f64f20709812c81c20043d8208c104265c40e2e0a09af3081de00c82070a6306ac8ff82bc07363306c58792c2e0a0b8b04a5826bc15b60b5b06898244c14c62420a901c20042cb60b5b05c58252c2d56091b0f25822e4181a75791e095e00e3f7a2421067e8244c2fb27ceca801c33242b5a0bbd0f1e824f4e5fa0aa8a7fec20042e6a2c41042659ff6100208c90640878441a2217d7051b85e5c12c60a790435831ac17161f8b0b2d85b6c6cc60d12a2fec2b6c3db60b8b06258596c13564faca8fec23242cb6095b05c58312c17d6162b119889a92adfb16dd04b459bf61a2609130b319e492b5fb1dad0f2f5abf658a239e2a57ec3414bef972fd9d6b824caa5fb09850f8258bf61856162b05c58312c2d56084b04ad993f2a9fb515119e1593f63f7a4ded3c7ec22e4a46268fd8400822e451066beca87ec20043b8a1743055083022befb2e411c0c925f29efb2a0106778285c3c2e0d170f5d82eec18f61dfb0edd8781cc6fb757d0fa450df61856417d05c582b6c4c814d7d8bd09f0c2eafb57850664555f62b5a59a0b2bec3324b8621f710554565f613320d990b9c525f610021fbd06cc82e6477ed417d8fde830ac2c560b8b062582b6c12b65630b33ec7ab4e9b1467d8629830caf4fb0d052a3e85cdcf8fa0bd515009d1f4b9b20d76be3ec3294c77a1ead06bb9d1f669c6447caa3edde14f779647da7ae87ef288fb1737243e941f414aa611ca43ec2e2418aa1f88a83ec772c2f961fcb05c58312c2c96165b0f6d85c6cc3c967bd86649007412657bbd8ad698ef4d77b0aa50b0752ef63e6a3098b9dec2aa42c121e40b1ded2e742eee6b5d0b4c9be7417761dbb0f3d85fec1a8e17c70bb39dfb43f7a4d3d0f6a942f419fa165b0f2d8256c17161f8b06258772c10761eeb059d9d2f41b4a09a50b07856dc176e0a330b1985e4c19a62540ba5ec5cdcdab21f890f308d38c1aee160f3de082ce4f87950bd8b079bcf41b4a15b72f9ec5d647fbd6f3d8fde85cdcf78208830bac858cc2b6e083b0f1d87a941716094b05db85bac10566d59296c87e229a7b1fbd0b07923742e6e4e3d0fc48772c3f96082b05c58592c1296165b0ad5878ec4f520cfca71ec7ef43cc234e30b70835dcb07a0cfd0f2d87e2c3dd674d9261e977b4176d7c3daeac82edce9b24c3d86008f3cc3f6a1e410668822245d85583d8600821f43c6609030f018f3cc166a1fb50f2082bd418c60d0d046182b0c85ba0b8b0ba582eac2cd679dd38ee826ac2b560c4b0b2587b6c2c7616130519858cc2fe637bebceec2ce48dba2b99102c828cae3bb252f0bac835642b6e1eb7055c8b74c13ca65ed0fea87f944a3146dd859c8ae646f7e0cd305db9988411121f55051250b763f7a1e330ee582b6c10766d590b09828cc2c6617f304418364c9e4148ddb12e835dc81ba1e613a7650376195a7cd91b74972247e314f5d867e8596c17160adb06898244c2cc63a18b5aec310cfaba0819054c98474bf3a5ae0beaeddfb4df3a0bbb0edd85fec2f8e6a5d30ae835dc2c1e50a1332e82edc134a4f58b0aec583ca142665d05db826942e6e1f890f309d362ccbb0839056995d647e220a32b52eda1742c1e6c5d06bb98976d03a1f490ba487dc4d4d9))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16dd12605e12e195a0d76ac25d1e2cd415684b8fde8362c3c960b8b04a585aac16b60cb9045c85d64a461778b8bb2879643c89678b919899fca8f1715d515008cf0c2e927511050b5ce2e1992093305038799c41820a5d0b2e87af29b171ed112c55d62e18020b0d068682ed4c1b1798b8fde878cc10760a3b05c58312c2cb6093b0f6d93b8c12256e8b8516879443f821e0cab45c3004f23a087ca345c7ef41b161e4b05c58252c2d560adb05ad8b94c19717c8b98f18938c99156c8b841599fca99172ca311519840aa9170b310fd08790289171e1d3c45c58cc17261f9338925222e9afa0c00b845c56ec174e5f0ab045c3324177a15e912b957c2e187a794cb785c58ac69422c51337055c2e51820bbcb385c56ec164d470b862782e743e7d5b0b96918799ad6171dbb129c82eec140e1e1733de8d982fa1709a52b225742e1b4a637cb685c56d47cfd4d0b8664876ec4a720bbb049e8281cdfe6577905545242e1856350f05c58e83ac2170a070f338785ca4863660b705c285c1a2e1ebb063d8299c3c0e313cbd05c56b481515a0bb9058223ad4171dad2a7e985b2e4171fdf22f685a2c154a4c0b060e82e74a9d94c0bb79996db2e81709e105918bc6445a5440b84998799c3c2e21cab405d2fb41801480b85ba830f4177a600b853387aec104e0d2736685bfce67460932a7f9dcbf463c177f385dd95fce140e4612b3f9d37b411725df3065c56fce1302092125f9c2fe43df2242106ac82ae287e70b5935f65f7ce182240d8aef9c200410920c49065082b04130165f38400965f43f7979f3840087ef413320d990657894bc1a0a5b72a0f9c20043f7a4cf3061a828d4183e0b5f05068246c16360b8b0625824ec3db622a30682878cc5e0616631720826ca99e708010fde9adcc13320d990ba782f3ca1e61e5517d088a8aa1e71e33068287ce42d5609ab05c58312c12761edb06898598c95fa09b2adb9c2a947f2d6b738fff95ecc3dee0c9f05df915cc3e6a0a0d048d82e2c127622a3068292ef28ae75e730682971ccb3c60b8b05069d9cc15b65d2522395f9ce1b520d70af39c322c15161e553e495d9ce3f7a0a0d06069bf8ce8e60a8d0b8682e2c19360adb06258284c12b63e62ae39c24ec454659e33a39c2834181a08b53429511ce10020d052ad99ef8c14aa1f252cf182834181a08b5342982604171616a13e0955ece11921e33329985e743f3a085d062e8275c11ee0af70fe78227c3ebe09c9335985a2c16fd55b3840087ef4a4060cfd3d498246c1a361f1b05c587e2c12960d8b0b4d876ac11720cb9061c9e40acd671699068290acc18c61f35138c8344c6c663a89056d50acefe661e610f709780c6c660d8b05c58352c15360d9b056d8344c12c64ffd045f955f45c025c08bf99d6ccc154a0b7eb799d1a0c9e6716bb0edd87aec17760a6705039400ab6671fbd06829480c19fa7a93058d87c6c1896094b0f6d876acab3975338efd8781cac25653386828200411927fd30f98822c419620ab10b5885f24192e0cb70fdb859dc19ee1df70407834042b92747d054c9e0cc3cc24233052a9204a84674bbd2cf183034a866272135de9d50aa8671fbd0b3a9af84cdf97833b989878943daa0da50b07856dc2d165f3d2aac5ff4e100208c90fde878cce9a641d33f69831f418c61f350bfa82c846c661ee105709378c1b16178b0fd28299417161f8b06a5821ac15360adb0f0d8784c572664130566835d283a74b29048d5fb4e11921fbd0f199334c10ca0a6505e48d8cc3dc217610bc58792c3f16094b0fa5879ac16b60cfd0bec8946299a77be31b195d34e10021fbd0f199ba4c977a7b1337299ef8cb3c60a0d060685cd4116a685304c082e2c12ea0aa1045085b2c1a560adb067e8344c12261e5b04ad8598c2f1a0b8d0fc58312cf926172b0b158302c14164013046483154172a16e9051485ea4194a1f2504b85b94e100208c90f198219414ca1ec90b999814c141a0c0d045a9a14c17160adb06898244cf1621e5b05ad87e2c12961e6b0f258aea413016853840087ef41b16165b31095814e10021fbd0fff8246c1a360b1b0f8d82e2c3f160c4b04a58226c1336165b055585a6c17360a5b05ed87b6c3b56170d067e8344c122609630f21822e43e720aa50f928294c15b208b5056099c4cb2056e93864582a2c2d160a5528498317cf9257a93840087ef4141a0c0d045a825d416863f5304c05f24e10021fbd0f19826ccf7c6093b059d82e2c1896091b04ad82834a4260c0ca849c7cd4141a091b0f8d82e2c12960d8b0b2d876ac57c5671385d6879b411b97b138fde9bf8c123671e1058d5cc4e153a7a7ca989c23ec15f61ebb05dd8201c2ff654a2a689c2674137a0a670f338259c3d760bbb0fdd85aec2ff616fb18435844e17a61e02a089c56b467865151186782cc42da25860ab09c2674a945661393ce823ea8c271e6728015e84e187a0becad09c2004119217b104388cc22a42708b53109c33f412ea0980be09c32ac2d560adb0f9c8344c12c60ad8b209c232418c62781143082ea41b2148138b0785a2cd68675433e6c5004e9bc636330f9a9af8adfc708010fde82834181a1f35045a95b8af7c77cc90b3194f8ad7c71fbd3aa19480c19f953e38f198212c8d2a594906258338ce2d14de38fde828342fea3633234a8590cb29159e38fde878cc12360b1b350482e2c1896165b049d87b6c9dc70d1306319fd8aadc71e750b3a8a1028dc70801046487ffc3e0208810640858443c220911068882c441052089704cb8295c1aae1ed70eeb87f5c2c6e0a01048085b243b920d052fb15fd8edb860cfcafb1d188c3cc25ca30b4c92d8c183a0d370b4582a94b2c67cd8a5b1d848cc6c6536385ea91c8ac6c715ad23319558c13c20a9738b19d58ed0da59ecaab1c7d5c1a6e0aa538b19858ab2c717d90b718d92c1225716392199d18ceb856163b3318b604177617c72b319f3641886667cab31c787494c56663a06c82a5a8cc71fbd0f1287b54e4c64f5ca531d702419ad726386219118c152e) (ReplayFast.packedGroup 6 0x447bbeac879841a0a08010f9f913ace1560a8f04d2836943dde521b04b753eee84760d05375d55eee2cb6095b05c58312c3b9616ab0b1599e2ae77772eb32f554eee1b16084b1c8982e2c189616950b0a833e410d6162b059d8ce4af3770adb0f6d82e2c1896165b04d58af8ac3770801049082c8413995ebba0819f20add777cbb048f824fc147e1f3f0b45913ace5755abb840085d041a821e4cb95dc56b485764ded108150aeead060a8ebe5dc76b491766cbba7999a02a99770adb0f6d952ee17160c4b06c58596c135668bba6f68af8a91770c01043e93cccafe60bbb0be38329c2f4e17672b459d364187a0b7504618f3cc3e860bbd040e97c2c14ce17ad0f5d948ac3f6a08270693879043e1a488aa29dc7ef43c6609630b318318c157209b3067e85f6444757e3b8f198258c2c2609e31210826ccdfda0d590572826342cf16a3b84ee835343f2225112a458783284770ca50552834943e4a0c4f0f9f833bc103e0c1138ad5e0ee3f7a1e330b8987c4c156616b305ef82cfcbdb61e2506829cf6c95361f8f05ff85a2c1066083b05c58362c9bd973db840082ffc2d160833041d858ec3c760b8b0b258252c1b160c2b0ad5820accf161f8f06d2826943ede709b0bf75fb6e719e680aaf6dc341417fe168b041982a941076163b0f1d82e2c2c96094b06c5830ac2b56082b33c59f7cc3f1d6cdb8fde878cc3ffe6c9b058985c4c3e260ab30b59828dc3c6e1ff7060787cbc3f3e0bdf04bf827fc19fe169928ad858142e0a17af32ad82ffc1002168b0552820cc1076163b05c58592c1b1615ab1db15956e6c660d8b05c5820ec17fe168b04195c56eefe62080a8addf16c154a0bfea0addbccceac57e5b95008285c3c2e0d1705ff87aec17760c7b0b52822943bf61dbb0f0387e3c3ede6deb2e855f16e1a0a699b04458575454020a170f0b8345c17fe1ebb05dd831ec2c661dfb0edd8781c1076163b0f1d82e2c2c96094b06c5830ac2b56171b04159666ceb36439b33c587e3a873746832b0991e2c137e172d3da45d66ea3561f8f23419584cad3a09beaccdc7984aaf9699b85ff85a2c2c66083b0b1d878ec1716164b04a58362c185615ab04159ca6cc536678b0fc792a6e134a3832b94dd46ac153a1f8eb14dd3ccccf161f8f23419d58ad9371fbd0f199846c19460aa30beb857dc14fa0d7d06829bc6ae137421b065c5426e15b61edb05c58312c1b166f2ab78dd8c6c1b2a0a5506568784c15b61edb05c58312c442609ab058d9d5e2c6373c83056d87b6c17160c4b06c5826ac163636330aff82a9447220cad3abc5246e12b250cb05ca832e2c2371fff3ff58775c3dee0c9f05df83414f835561b8b19828cc983637cf0681826cc2fe61612b90dc33442cc1521b9cd789204843743f3045c5f06e8856363306569ef8a98371fbd0f1985aac13560b8b06258596c3db637cf3fd0833f2a0370cc90f8c82c6415517febb1f598baabfd7566104995bfae19920a17068b87aec18f60a670f0382ef4889617bca5f5c332415f60a07275058fae2dae0cad2bd95f7ae112e0af72c555b7ae8d064deb855282abaebd70c010bd089042cbd7536b3c15517ae3ee20968bcf5d1a0ca2f159eb845c832e4524217d923b5547ae3bca0978b0f5c5cc46a065fcabf75c233417063310b775c2004119208b1065882ac42d621df70407834042b9263bcb975c7b44ab5552eb854e82a3ac5d758ab2175c32b48dc57ceb84008596c16b60b8b04a585aac3c963590a275d23ac3f7a1e4b15c488b8a91d71fbd06c58792c1716094b056d820ec16b60a330b198df3c1a062ff0a3b5c20043f7a095906ac8a10296d746e3065687d5aa6d70cc90f68956acd2d61ebb04038349c142e1f1734d5876f4127a33b13d655a5ae18020cc9047d8789c162e0d310fc88314414a268ab05d083684f8d61617048b8345c2b761fbb063d85e1c2d0e1e0729e55f1ae1992087d04999aeac3b7a1e3d049e825cc15520c0705038581c2b760bbb0fdd85e1c2ece16870b5c820143ff2082d0ef182d543c0620512ae55aeae126608bd0f6e8253412e61e2d044a82f8c3e4e0a05063d87e1aab5709673ee587eec3f2216fb06985a6ae19920933045e9132aa3570801046485a2c8eaa2989041d878ec50320b8b04a58362c1856082b1198821242e3a434b04df58aaef156165f051f835dc3e7e168b1a915d2ae1a6209c13455592ae180267e106645e2ae13c2442aac55c32b4ca6568ab9d818300291570d390fe25c2ae98561f3ea855c2f545402661306985fcae187a0b7505f65bcae185617cb04d599e2aae57680b3395dc22c1375472b8fba9ecae2e460d0cad95c25544546093b059d82e2c18961dcb0b558212ccfe56d2ba1e6834329a570b750f165d4ae2e46160caa95da02caaf9652b8600821f42c2e7ec30add8216418b217872021584ae18e22819231587ef42c661f9305c9833f4bec221e8a315c596c12b60b8b06258772c2c562ee8a915c7a74c2166b0b05dd9a02c2f8e6d0aa615c5a2c4205742b861e949842dea600aa215c32b483e5782b866485ef46dee570aa415c2074165a090b0b6185f8a80570a6729305ff2e3e8617e2afe5c33242f7a20e905338259c3d761fbb040385bec166217310fa88cec2a79716b9055487c543ff17dcb86008299ccb961ebb04d08c482ab970d6305a65972e19920a6704b387aec3f7608070b7d834c418a20aa90f8a8bb22bd97080104648328417e208b905148c98c2d557acb8664824cc3da20d31047d85bec3d761fbb04038349c142e1f1704b3830f43b7a44cb84ee87b74155209730f8a8ee445d9150cb8400829e411820878bfa5c2004119209551151824ec16761f3b05c58312c12961dcb0425824ac1892084921a5c31c43f623308aea5d55942c656d4b8efd87d229a971e33146f89abc11921e33041d830ec14761e3b05c587e2c1896094b0615835ac2dd60cbb0ff5820ac46625c4b04d98285419a60d550fb2828a42fe21789297e82712b89708c90bc9823942cc60af30fae9c7e28897)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b505da876d4157e1e410f01876ec11860bbb2cca8281c167a0aa904b985dc418d2176f06299bb52d0af090905848f70ae0af1ed11ccc82cc2c0af57b3050e856b49a260cbeb7cbc810cedc14f978fff878fc3e3a0abeb3cbc28a417620d88bdcbd765c1aee63973a518583c123a1736b1cbdf65c123a160ebecbd105c2e6d5d978464878ccf02e42970fd2821942d3e0b9f0f6482f24123e7a970ae891a5c17160d8b0b2d9da5c2c963be2bb4bc7ffc1156081b182151a5e3ffe5296bd4bc7ffc6c661ee106c582e2ca52f1f2b05f58c10a852f1fbd0f1992c5c2e261f13059f87e3ce94650971b198362c1716083b23aa82ffaa12f08012db6826941b4a0bff0bf787dbc1866083b0b1d82e2c2c960d8b0ad59c26a962f1fbd0f199505cfc2e0ca30b51829f41afa3c8328b382b6c2db61edb05c587e2c18960d8b0b4d8d8cc19720cad23735f85ec42e1e8f36aa9d89c882d7617a0439a12c8bfa0d1304899890cddce16ab05c58596c6e41621786569705a842f09b920819fe0ab82f32a11b199305ef3767466ba0bde59c3f79541785479905ee9464417a2b396db2f02f56672df3937b413c20d8b0f25828fc127e091f05c58252c2d560adb041d82d6c3e7e6ca732d356f9ea6c669e7051f824fc123e75e70f9f50f9e102a1dd906aa833942eca3052baf3d32ecd94e7d592f5385c14b3d61eaeb4f3c24742bfe0b7f062f832b4c6ce0cb92573822e2ddcf0cb9045c87f64a52956e784b197aec1a2546e7840088e443d8208c1062652b9e3f7a576723459dd9cc1ce0cfd0b2d8796c17161f8b048d8786cb1ce48e70ffa5639e10021ec13e755239e100216a10af1835d2c1cf08010fde85c0c19061f591e099d02aeecf4cbb048955d9e10021fbd0f2182d0c18725949350487fd43d820980b1b3c5aac13560b8b06258596c12761edb1b909c40cfab145678f6a9f562f2cf0d8b2ca48ed4c17161e4312745459e3f7a16ab04d582e2c1896165b0f6d8f20c19f95667a24182cfacccf0ac106c45199e19727fa7045c5699ea4f20bbb0edd9b89ae4cf41870f195499eaafa5279150082eec9a1617c73abd5319ea6c67866ba33c344c5c820c630b319b932f0cf1ead2c33dc89c719e6f9d05dd85f1c2ece088d35435fe9e100253ed0fde5be9e10022be30af1914ecc3765abb04c05ee9e99765ba7b6538584cbd4e09e320d394eec17164ded345d821ac11727ceb047c9246acb4f68bb0bc58212c3f160c4b0f3587f6c2f560b3b25535069e1b16165b345d57a9e2d5615ab05c58592c1756166b0b2d85f6c1276163b2553d14ec2c26242104f185b8c7ce25ca784e9830cad94f1e330eec82054c5fa2331299385aac3d5609ab05c587e2c18960d8b05d5859ac2cb6093b065d87fac9bda453b06aa8584c13c609b32e2585b9460a553279297822e49bda1e8906c585e2c14960b8b0fc58592c17d61eeb0bb583554bbda1e850f825449e2f8e0c0105ba9202c6e063268b713c5f1cabc2757abb13c575454020a170f0b8345c3d760bbb063d9d4cae44f38cf2913c21f4187a0bbd05338799c3d760bbb04538369c16ce17c733435e09ec80e088b0aea82f5454020a170f0b8345c3d760bbb063d823ec3bf61dc70673876ec3c0e6cc70b9694f1cd9b64486a9e3df71c196e79472abe5f71e1a0a6dc6aee3d611c10f96dc7866493b1c119e1fcf049787cbc155e6cdb04e79f61c2e620b3105529b61c678617493763c7ea48aa14ec7aabe87984d58e6cdb340587cfc147e72c6b563db36cd0160b3eb963db36cd0164683048f82a3c154a2102b663c7ef43c665b470b8987c4c156616b30ffb87cbc17be0bff0419820ec17160c2b366d9f96c167e680b34c387e3c46621e05268356d1e100208c934a3822c419620ab10b5885f243f920cb70b3b857dc1a0215c93d3e9e51ed9b6680b06bb5a51e828e1fcf0faf9b36caa560a3ea0a3c7ef43c667847065182a8c3d66092f04ef857fc14260adb0f6d82e2c18960d8b061585f2c13566cdb049f9a02cd30e0b8f0b5283414cf15784786829a11ab08f1e8305a95a11e930e6047366d96bf4890d6047a6c382abcd9b609cf0ed68ca8469422d8b3ec382a94b6e6610733c59e22cba960d0f0ee79ef84129d7d87860882a94db0f352306875361eaafa680b364d87cfc8d060a8f325895c1ad30f1dad2c255261e119e0a1f366d954ac123d41878615824ac86fa0b8b04a582b6c3e764430b343c5eb4be16568b04619d362d50f087d37f597fac14ce1ebb04138349c3e1a568b05ba830f4e9b264878fa1858b2890f0c01043e87f8c126a0d3504fe85ff4ea561e5ea043c24ec16760b8b062585aac10964906ab83d13ac7f2e6107248599e2ab60f1ead04e75ac1e198e1e671b3082ef41992093327f98c7842e162c56a683c20ec2c761e3b05c58592c12960d8b0ad59b22a920f095b26bd5c41e2d16798b3c455841e3b96082b285082e2c12961e3b0b199c0846f7d6607846487ef4189208490fd882fc414520c2b05c5820ec62320a33067e8290c6a61740785869e9ec1a196407843e9b36cdbf60cb7046787f3c125e1f2f0afe87ff4139e1dad26f583414a7f60d0f060887f8cafe65bfb85dd85f1c15ce17232c9254feeb6563523055750fee3da21ff914c582cc2dbf708c930fd85f243f9216770afb87fdc1aee1dad0b0782a941a0a6eeab0fdc300410fa783b2bbd824d41a6a09fd0bfe96bf43cbe1fe32bf982eec2f8e0ae73a9554bee19920c110f0688c8c3b8e0bc70be387f1c3daa17050f5d856ec17761fbb04038285c2ef60afb0f338d9843ff60bbd0fa4831a44345577ba7dd878943daa6c7b0ed69b2eca6f54b7b8b2d826ac9af5537ba93c9578417761dbb0be3959eceaf54d7bbc7e87ef2eaf70c010664824ccf4164549049e878f412e615dd05548201c3d760b7b047d85cc4166247113745559ee180261eb351d97f2af4f70c01293d821f2d4f717bd05de82b745845527b8bba9efb2c4f708b9065c87f6410725294b63dc247c127e0a3f223d85a2c3e7d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb06188241c140e1e172337825cab1df0a3d2341826ec3b7638cf0add82eec10621707119083324140e1e67333759dbe11461df70f1787a7c10fe09ff0eff85a2c124665333df19d5bc3cc20aa5260b5d5bee2de6f39311785fec17767daf05ea856b497d5716f8aea9f6baa2df08c9061485f5c146e46e2af37c5a2c852d6e6f84ec835e29cdf6cdb3ed78798484dd666f9841856f28cdf0cc90499856cc15ba440b0b1e82aa42fca45eaa137dd1bc154a64b10557877fcde65746fbc378233c3d3e6f330b875e1bea0de1df7043f877fc2d1663aea837dfebc196e6f330b9b5febe9f5e1fcf379987a3a9f5f63af0b4582abcde660c4ea3d7c300410fa09330ff1826841742482aa9d7c2704142163af865690ebee82e4c16bed7d1abc196e08cf0fe7834bc155e0d0f0b4582874154a1dcf275783694134a094f05a7832b4f7c66eaf9b199d85a9d5f0cad22178593c2e0a4112a357d72bce55e7b970b459105c189d72af8efb87a7c10fe1dff0b459885ab95f0aa53258877fc882d74af84ad8af8aa95f091d364d592be10fa093305898324c152616930f49821cc2c6e080f0b9785e7c3bbe1e7f0f7f87bf417fa1db30bd9960bc2e7e4e2f3197908bcfab1632f86008575417aa17ff04919b36c123a0a1d0427856fc2e926c452989877ec2c7a0b310b9887aec1b4e3dc30fd087fb29c5f422f3ebb85ffc12466cdb048e82874109e15bf3eac85754c45f6f393a76508be2c0a17050fd782c8c2ffe168b0552992dc885f32a11b199085ab05f76f704279313cfdee7fcf0ee387aec9c9d7fcf866494d3c959e16292ae798fdc2c0a1f550f6a82c14194a7dcf0f5d8299c2f7a584f0bff5f73e2bf608870f23922ac191175cf8f0e9c41aab9f0c0106c0831841a1a5ecf1f409454417761dbb0ae38269c83ee5df6af67c7f8c2c0a17ff0b9185a94909e0ae70adf82eec2dba4904a567c33243fc6764f3a67857a4177a1e6705dd82b9c2e4574cf86008332415520807050387aec17760b7b047d87e9c14ce1dbb05de85ef4d69e0d81063085e84ebd61e0d0f1885c14a89d6b4f8600879043dda5ef6a9a7c332417aa4e4f0f5d823ec3d8e16a7053382cc42e621ee924a782aa4e1160c06a4a7c33242cd20b91062887ea4137a41f7053a8faca9c9f0da72f855d93e18020b0d068683184949e1ebb0533943da949f0c01066485aec100e1e410554987dc3f822e10a627d413c17aa644eaa27c35343ca1644f861e82ef468c217ecac27c5b742b7e484f8b45878746a45504f866495a3c2d7609bb0edd87aec2b760bbb047d8291c3d8e1dc70b538251c7d0217310445823542daa15d5041285ffc3fde48b11ec1859a417220851062887ea43f5e08ed05a2824142b7e0a75047787874161a17c326a555a3e180263f70445823542daa15d50bff85a94d21e4f0f364787904d3a23ec2b647c9f24d3a20c01059885cc43f8217c10f069423c19da374f0b535423e5d927a61051687aec137a1fa70fee53c3e18020cc90ee382f1c2f8e1ebb0add82eec100e1ea7043382bec3cce0aa9059885cc4c9560be90fe087e442f8209bd067687f72d21f510f0be382eec97d5510f86009583c3c82316b057d82eec15ce1fe323955583e17221731047d833ec2df61ebb0add87eec3c8e0da706838261c3d4e09e704b3820943fde500f2407856fc3c3a0d2337fb5203e3f6a16dd0fb65403e13ba0bb51d91826f42f9a1e0cb7fbc7f8c2ec647f704b4832f42fd947f78600820842de21779047787ebc120a4d4ab1fbcfa04177617a72f85577de18021e413cfb82cc42e621fa1062899092f3ef16fb0fdd8259c2f7a09dd053a8c562c3ef4cd10664507de2dba7530bf7bc348c2ffd5ef79b8187834176a1fdcbb7bc30043fc660f70f6a857547d020bbb0edd85fec2f8e0ae70b9182c341a1a54f706a483084c1b154f78600831843c821fc10b9885bec3f760967287bc7bb4177960f7bf3b82f54d2ee7d770fa494ddceeef0cc90b5d876ec3d760bbb047d8281c16626ec70b9854dde7e0e08fb0f5d9beb2faef0cc90efd85fec3d760bbb057d82cc42e6275eb0f748f70ad2ef17490efd85fec3d760bbb0b5d92faafcef56770bfd82eec7d020b053cdb559de19921fe30ba487d24cb6e43b727db921dc3d76082706938779c3e1a44770bf182c14a2a2789d22a4511de18020cc92c129222c9cf14877847d87b1c3b8e3f072f9b82c142e0a4cd72a3653ede100e0a070f5d82eec3d8e1dc70fd38299cc4ba546d0bde82dc43fb943b78ff19f9e4100e1ebb0ee38339c2e46758ab2dbc5aec4d42608abcdbc33243fc61dfb0bfd87fec3d760bbb0fdd8201c104e1de7057d8799c3f8e16e70bf182ef42f7a1723058683434b96e09dd06a68e84415515cb78f86960943eea3dc30516878c2c96f0cad0b9f512de3ffe0aff285b902dc916f168b0b7f5c2de6c662be2a85bc7ffc154a16fea05bc7ffcae6e16feaf9bc300419920b710be08f842ae6f1fff05829e55c812a0c01043e87ffc2e0a1daf364a9b8dcde7274ed0efd87fec3d761fbb0b3d87f1cad166d0b05ba8783413061fb50f01879049eae0ac3390d5b8de3ffe4e37855f8300410fa0b753b6b85c2412120b092c1b87aec3bf61ec70ee385f9c162e1f490f06834343b620c2104c19c55c14e9583786008332410fa1fff0b5d8201c108e68573f3c8790415520a850fa482fec2ff61ffb0add82eec3f760a7b06838591c124e0867057d87f1ce5ea09690f18878343c062591059a82884188617dd04a28258c1ae6176f14218796418a65fa0bb6bc21f42e921dfb0ffd87aec3f7616bb04538369c3f8e568b0bd6878343fda098316fb5335e18020cc927ab87d243ee240d70f5d82dec3ca21e31066887ba4539140d78600833242d76080739de53d5e1802087d049987f8c3bf61ffb0f5d87eec2d76082706938779c3f8e1e410f8685e843eea488b0f168343416167fcabcabc7ffc183a6cdb0b4e878fae2af0c010664821f412661fff364a90a1416ea09090584834343c1a) (ReplayFast.packedGroup 6 0x172f058085df42d328d81048785a94123a0cad3cf96360615120d050656903fcc73d95818f1987ffc853ef6810589832cc2d660a370f1b87fdc181e1f2f0fcf82f7c12fe09ff067faba043f1e0a99366d83074aaaa451f397783414ebddae818b5282474a356731efb40c7ffd850208a30beb820dc2bee0bf704978267c13be0c7f0f7f87dfd15025e1f05c762a0615326cdb060e925548a3e72ef0682937bb85030cc90fff9787d7602c7014b80a32043e52eb0104fb63206199209330fffb3c0414ba165d0f6b8575c105e08df0bdf82a64d9b60c1d0656b42042c0a17056e00856bba1030d053df1afc042b5a605704de92a548d05bf018f12826941b4a15ef375782dbb9e031fff75808775c1a0aa000eb80c77745a3197018fff8363c131eeb00e380c7ffc3e3eeb01064f6ec063ffe0cf70f7bbac0683fe16996e808795c18ee0ccf0f0f8217c3e1e0a9d7e809bffc2e3dfd018682832b4983ddd018682a34033a030cc9049982b742dba225cc680e5404152e17370b87a80032a030c010664a9805a8021f310f58826c4112e08770bfb8283c195a0a9d3ef5828743eee15ad0552ab80416920d4904d2836943cc217b73b0b876db5c0309330efd85fec76821ebb05dd828f4142e6230d300c3004199216110b8887c44192e1657061b824dc195a0a9d3ff58287415aea2010ad6942ab4403fc010ad6a080738020d30fe00c5c143f2edc018552910bb38030933047d85bec3d761fbb050b8259cd4f5d4018ad69dffc85d6f8010b3b8287d4001f801c4008233c3d3e0cad054e9e09c983e7954c400e8004196e784b3ff5830758001e001a3419905b40030cad200f70006983e5fff228f9567abfff1ebf37ffc2874ffd54fffa28f939baefff087d04998280c2c060c93054985a4c3dfa0a9d32579ffac2fc24683050e85aec137615bf0f5d856ec3d8e16a705d38223418ea0ced061e829242fd941ff8fab82a3c1a7e0b7704e78797c2e7e0d1f046b82a641a0a5cff05ea9ce7c183a44172341828c4719d5cffa27f8a8043c2e0bbb0edd91a0ca6c544ffb47f9c3fc183a415ab47fc7894a1fe70ff854e9e09aa1ff0c1d37999ee5a81ff0c1d2a0f9f552beff1e3306aa8785413661e630b098ee4c48417b7f843e87ffc111a0b75273f85aec13761dbb043d87aec2b760bbb063d8771c164e0a270fb3878341a1a1f0d04c18780c3e86162d061e85bfcdcff5adf2b3f539fe8cfe4c672b3fc7ffce77e16fea33fc21f42faa487f061e9ce2c41820bbb06038581c2f8e17670add87eecad161e0d05938589c13061f0d32438780a90ff1fff2d6f85bfaa0ff0c01059885cc4cf7e0cd10403879043d7617c136a559efe18020cc9059885cc42da20cd11ce15cefe3ffe4fdf06c7952fc17aa0ad50f6a85c14896e6c950ed79d19c49c64c8b04b182b6c3db60b8b06258226c13564ebf379c938da9d7f463f2b45820043f7a087d066682dd42e1a1e0d059a8260c91ca1e030f488310c7ff20cfd06908a64aa97f0c01043e824cc3ffe523f05ba98f7c11f60cfb057d87aec2b760bbb04038209c1a4e0b67050b8271c2ff617c72e8587c348bbe79eb2b45878342ede0abf066a82cd413060c530f01829d418861f430fe082884125a162d0f6882cf47ae209730ed7835cc12c61e592fd08a10a8c7f1dc70fe387aec3f7608070ffd9e7aaa47f16bb0f5d823ec3bf617310648833243ffe3d83042887ea43b5e1f4904b1826941b4a1def0bb787764ffbf1e590bb28983c2cf14fdf8fff82dd4f7be67df8fff85c14adbd7bdfbc2f82afcfdbe63df047d943648bbd63df860082cc42e6216d106688f70c3c821ebb0fe08b40a8bbf08fb057d87aec17760827069385f1c3e1a60df06865fb7e19921fff1ec1858a4616656df8ed78258c99765ba71a9156b7e3ffe501b064c8201c180e0a070b038363c3d7615bb05dd87eec3b8e0b270edd85d9c2c4e1f0d3c2f82afca1bf568b306fc300410fa0b750f0685ed43f6a1e030f2087d0c19a2092cbdafc312c10964decb5afc21c42f620981051487f64182a35d304c283552dabf1fcb06c487fc42fe20981051482d643eca0d55046282112e2bf0b751b915457e17d654bb0ff55057e1a461dfebf2fc5aecf6b217490fa4996dc17aa7776b32fc26f42faa1ebcbd2fc30f416ea09bd2d8587832e4bf1ebb0b5d9489ac4bf087d05869b17cbb8e75e0b62fc21f43fc63cf305868780caf421722bc2fc7874c20e44eb0400937b4af76612b04c09981c2c320c19119897b2c1856328905c58c542f73f0c3d269556e7e17766b9f8be382b9c890d739fbc1394e7e193a52eab1cfc2a9469ee09a506d2997cc1a9e39af0f275567e12467827048e939baf33f1dd3040e5667e2eee161d0b9b91a0cc72d519f849d82cec17160c4b0b559d2badd3f0c01066487ac43e921f36b34fdc26c1001469f8b2d82d6c1716094b0b558792ce505529f8b8285de2c53f6e0b066450a7e3ffe179d0b6b8275c15ee1fcf044f82d7c3ebe0bbf0fdf821fc2cfe1e7f2e8f92c7c147d409f9240822e4524217d9294a53c7e3d4247aebb8fc20043f7a2481045c8356412b243ecb58fc5a64fdb54b1f864e94c7ae63f16993c1354c7e2d32631f8ed69fb6c98cd7d1f8b4c9319aba3f15f53f0f87a3c1532691f288f9147e54021e172d119d28ad23f0c1d366d8248c16fd511f85bf8248c1a0a4e6ebf0fc2dfcbc3f09232a575b87e3c66176506aa87854102a09b322508798c2f262d4905225c87e18020b0d068683084beb17c1f860085e8418c21e2ca60fd507c1646516eaa0fdffbc2f4a1fb70fa78227c133e1f9f052f85a2c1246401f85529705affdf676f2d779d89ce7dd4fef840087ef413320d9905cc85d3c179e0caf05528b3dae7df71ef3af7857dc2bfe168b04919e09c9bdf0aa52ecb5d7be3c660b2327379e09c2d661ff705ff82a94bcdd71ef840087ef413320d9905cc85d3c179e162f0597832bc12460aa5167b9f562b5df72ef15009688c3c2d72efac77824cc8d0616bb0edd8e33c3d76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe30bb19b9bbc823087d0fee857c4ccbe625f05169b4abb0230c010be087f043e921ffb0fdd87f1c7cfdb0118600876ec2ff617c70bb39d01c3e9217491f83823ec19f61ebb0add8209c1a4e1de7043387c3577c2488b0f20833c418421fdd3d2f6ef8610fa1fe33fe566f861802087d382b9362c87f608fb067d82bec2df61de30f5d856ec17761fbb0b5d82d9c10ce17fb0be38259ce80e1e030fa485d24130608610f0687904185a0cf10fee9997bb3c3e9e14cf0c5a2c14bde9e1f0208297c1a460aa5681087c3c1532ba215fc0876b41822b2e104d282bbdbdc3080170209305ce8ce1dd9040a82b6c2db61edb05c587e2c18960bab0b358226c2cb6093b0b4d826ac8a76a4e10b9c83504b7e5b2e1f020a43842e0a16af04b195b9c49c67467056d85b6c3db60b8b0fc58312c1756166b044d85a6c1356f8e15270f8104199a170d71b07e386100208c9702083504132209810514905341a42161525f985ce321c3080170209305ce8ce0adb0b6d87b6c17161f8b062582eac2cd6089b0b2d824ec2d3609ab229d833342e1ae3610648835042e620981057d8348412420bbb0b9cbf58497e60815057778d86149a0c4d06ae82cd4f4bdfd618bfd9ede37ac3a3a10ad6ad1841512a261065285a65c4c21e6117c883005c082f2616ed09e17c187ebe61046a87a2c54020a170b0b87aec2b7608fb0b83830f443429d01711085b44134274aadf30edf058842bc21066a82eec1af6088d060083324bfd6f54105338599c3fa216d1066887aec2b7668ab04038341c2b8256fd05547c9862e0a1eaf6930f288412c697a0f130cbe456041a261b58f9f47b84c308010464b8105df82627b342587aac2b561f8b0b25823acdabdb4618b4c98c7c3e7ee0410691bac0388c30c01043e87ffc126a0d350f0f8237c15be1f810f2fa8e85ff420c8f054c96bf580820c1105ea88c8bff43e041065296bf5bb420d233c2f8357cd73e0bbb0f0b8a805784197a18f19b81049976515f1651967ac2c2616ab0f558278c17161f8b04d98596c18d60ae52fbf64e8654021ead268568e862d16eea0e1d0c332412660a5d0b2e9997bbb4317ff041f877fdf341ada18bff820fc3bfe1f3f064eae683ab43e0411151a8084f6be0b3ae2d0c7cfd0b430b23364d7e6862d32b9a1b18f87cfc1a0aeea170d087985c0822f9131d7832949ffe64b0f0d0cbe44f04e7b970f12832943e4a64b127be939bbdd43e041052a88a8c12760b3b05c58312c2d56179b04258256d0d431dff0bff8e78cd17670b70fff85a64163a7826c550c300410fa1fff0b2087e6418b20b970b5b8333c105e0a2f0697822bc2f0215fd0ffea5284155eff81064e8273b294315ad5250792866c66519ed250f5c843c4a1ed504ea857553141d8a185c5bc08331431fe3055785a2dff020d2304e79e09c111ac0a1060896fec5b01c0a18ff18343c3c3a1dcf5e1082eec2f8e0ae70b9182dd41a1a1e614d2075c87064208d505ea85f543d162a0105578585c122eff810add87eec139e0b2705f38589c3fc6088d0f86994ac2fc6715ec190f8104155e168b7fc08273d82420aa50691822342d32b7c13c1385c142c9e09637c909ee9c1a1df921866487f8c182257f37f1082eec2ff615c70be382b9c3e92172305869a184c2c9c1218b0285a656f81fe218664858a42da2093d05de8599c12ce15bb0fdd85dec2df61e510f187988610fa09330ff185bcc17061762dd10f81043c963ad33df17a8862c566afd317e7288612aad820c510d199c2eddf22184d683045c0827b7ec910c7c24f33de2218b9e8832344431fff0f1fbfe042dfdfc21a4d88584b7843738b37ce77087c0820c131151824ec16760b8b062585aac1096dfc0ca10f810411ca179328b071086142e629f0f5d85b74f1c1d821f02087e544662161928fe8e78c6025f021f02095583604378173c1374087c0827be37010d37b50041a021f02082954fe958021f0209305ca33e22a2efe0c256cd1759fc18544abe03df830beb0ff582e2c18960d8b25bd6df0758821e6178a0b6f04183e0a1f062fbfe055282091eede0f8b043fbe0caf069b8583c107e15ff05ff8341552821f3f0ad6830041992e041358382eec3b760d7b0bd391a0c5f224e6f32589e09c2c3a1dbf4e00a7b04195a52617aa08299c2cce1ea10fe887b442da21ebb0add87904100e0a8704c387704f9160aa90f5c947ac10dd9ec1866e85ef414ce16670f5d856ec100e0a8706938779c130e092704f383004199273bb061e87ae531821e4104e087705d1820d3128f589403c58308010b45a73043d020acf7fc0aa5043d9d9cc18fdead30411fa0bdf7fc0aa504167db4c18fdea13043efa09df7fc0aa504127d84c1dca0b61058182d0c15860663069e3e0c00f460c300410fa15c105e09fbac5cd1b0c18446a8303a18308010640bfe043eada0c197c8afd03818308010b40bfe041aedbf41860083325c082e5417fc09e09c83fe0a890b52878741a0a0c3f4aa085cb4d60e0bbb2930835ec14ce16670f5d856ec100e0a8704c3bd5043d421fd10f6885b4414221eb9055487704997651eb365387abcbd4e59eafaa0c30050402742b29d765507c08243aef2a0c597c195a41f3068282474b415b9418afaaa504b5fa5b9f35836a5063b5a680b1f649ac1be2830c01043eb81042c821e990fcc83164132e0cb7046785b3c125e1f2f0557bfe042d1609cf068282a941a4678270ed6830441a1e785f0ee78223534830cc970209498490160a670b3385b443fa21ebb0add8201c130e4cbb05549b29ca3d65ea72cf58593b5883087d7c2085b3c2bfa1ffd0557bfe04139e1fe32d8396fecd60df841d4209f565b08308350f2fbfe04107da8418afa8300410fa4c67049a834d4b5fa2322f020c2f3c853da041ffc0832bb80831e5f2d7e94bebff0315f567c06fe061256726704a587cec4545af8184ce9307b9f0308010fde87ffc2d1609234ac087a6413320d9905cc85e643d2e0d97045b82adc2e9e1f4f056782f3c2f9e0c2f0b17878bc165e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2612d099ad7b62e30b370b4582a942d320c11285585a5d97220ad7410085c15a4c21f96d738f8104f7c694717b38ffe04166db671f020a29c42eae167704bb8577c2fbe1e5f623082e743d3a083f0647b8ac41abd8a71f020a51c43e620c970fdb833dc3bee080f06bbb31c4173a1e9d0b0785cddc5621776e638ee4c43b5a6b1efa38c76ec17761e1749d0651c61992e04142d89e62d3f621f290bfb82ddd10e21f375438c2e741822b930c438ffec535621e0ed838f2e443eee0b7546e89e84c540270a105d37fec772621e610652a00833f63e04173d88235c1a7e173f0b1f87cfdcea29ab1758079ec72b62d5b14ed8baec414fe0d7f6dd8c263c173ae750f5d8f2ec4183aeab0e5d8c21f5e962fdb10b7e877f42f1e0a99060887ab5da62e4b0fed8ef58572620c110427676c619920ca9061b824dc2d2e0b9d0608b44c3ab6316a57010656c6166e177f52d8c297c2d32ada0c2d8c5a2c3c1e0b370f9fa26c4183a470b6ad093b831363f4b16658a8e8363631fff0f7b828bc15be16ff702085a2dff02a2213cc5b5ac42d4a448b7b5893e5d0561f6b1f02087984982dd6b18fff8363d8d620c11415871ac63ffee041060e83675e5620abecd58c5a95a561eab1f020acac5ff026f977958c2a94f115b2b1c2d091c2ba563e0413ae78b73bc56316a53ae768ac7ff02177ee158c297dd86182b1d110857d579631fff047f82bfc2f7ed1310f1f732c614fe0d7f73a87d2c63ffe0a9f06cf8217d2ba1e4b18bc79f97d7442db3105ea85c14175e1dff70208348c154a6f0b55989d19c49c6802105dd82b6c2db61edb0f3382e2c3f160c4b0bde82ef41756166b044d87a6c1276169b04d583574107af8e13c8a9be9c2e19db318eff8348c154a9330d598c7f8c2ff617c7057387d253a621748c998d2fadbdc2507f05dd82fbc11f617fb1c209f42b3a631723390f7b4c63c4ae5310bc782695bb420bef5d108348dbdc1e531dd10937b43bfee04106919305b726309330fffb44c414e60937050782bfc3b5a16993257744c63ffe09ad5f1885e942cae08773e8f8327b7c631fff4718878dc181e1f9f3e8f833fb1c631fff5318820dc17ee099f3e8f87dfb4c631fff7020b40c41116168b042a879544546093b05c5821ad44620a570f2b831dd2ba20a9ed118fa0c5e8621e0f065785a643fbecc317618c2cdc2c1edda0e618c5844111a5a66fa18c32bc3c1e1fdf059b85c150862160f4f28610c6100208c90f088344465a61796f418c7ffc3bae0bd70f7b827dc185eb8d0e818fa7441a0a0c01066487ffd1fa217110f88822a417ae09310b4c942ac8d018fd18fffb17454fa21ef704fb830bdf1a1a7d1860083325aba21f310f58826c42b621729055b879dc2d321e0f61e88a8042c2e15bb05d39fcab87a30aa50691b81051ba21f773c2f87cdc1a920c3d1da06374616ea52611a309e84baba37d1f4ae8c7edc3e9e161f73a8717463ffe0897052b8775c111a169929337a7463ffe16050eea82f543daac1d10b088225c14ae58670eeb7074618020cc9043e87ffd69a21f3104d882ca42e520ab70f3b827dc17021e290f0782a941a46170504db8223412c6e2910f9b9ba7c63061dfb05fd85fec3ff61ebb0add82eec3f760a170bbd8271c15f61e670fe3879443c620a2d2ff594f3369a3c0d15268832bc1a464feed268c7ffdb1a20bd77c68c2a7d71a30cdf77a87634618020cc9706885c443e2208910f18823ec3d760d273dcf78347cea2161f2c33703463ffe0c970fdb9319c3deddf518fff876b4193def518fff942dc916e1fff7020822342dfe0d23373f79d4618020cc90499a794414ba165d04ae834a42c7ec1510f56b0e8414ce16670f338259c3d7615bb05dd87eec2d760d2705b385dec2ff617c70b7da8544111a16990bbf82a95a2a2098f74a887b542e6247110f2887f04f4bde951860087d242e927c1f0f2083084f4bdd1518bbfb2e44a1be0cbed0a8c5a2c2efdc1518ed6b0e8414ce1ebb0b5d9a02b3ca30cc90499af5842cca1e6504b28359412520bb30fd98347db3c2172d0ff1b8104111a1f2d0b4ca72443e1e0ca544289a02c2d7609bb0edd87aec2b760bbb0ee38299c164e0ba705f38289c3e1a99e168288297cf0be171f061e82dd4f73e665f0b1687b442fc6bbe11388858341ada5f0ac428f6e45b84290516828c348c14bd9051c02885c142d5e09637148601461802f391061e82dd58f221ebb0b5d8209c1a4e0b670f86878b48bbe0cd11d8385cc38f231dc70533878342eda665eedc8f81042e3e0a5f0b45a2e439723e04145c8c348cf0bdf3918fd6b4644111615d5052f85a941a460b7556c8823ec3d7616bb05b39177b5b23e041265d8d48cd94e5ea720d382e2c107665a705ad8252c3c964ded2cf59027c490216af0537859648e2231c304a2746461802b0910b9882cc419220cd10652b70859122e04104a087ed45f6616af04b1b8a442f8639e30f1182c342cb6095b0be382e2c18960bbb060d82a6c19361e6704da85c342f7a0d5d0b2678a47c0824cbb0b098278ca7764ded6c10a5e8339230c114788878943daa15d504d28369414be0aef05378348d8122d8910eecac2457e21d8918600ac24416620cd16448c79042d761ebb20156c24611f60afb0f5d82eec2d765126e048dc97c3f4e0a6767886fc462e622fb3064885abc12c67fdee788c7f742f798f11d70882f542e0a16af052f85a2c14be0d230552a6c443e92771d0bfd66c47c0821db15a88833c411e2171f05378314cef161f6b0475833ac15d60b8b0fc58312c2c96165b049d85b6c14d608db3f1d6d446180289110ee382f1c2f8e1ebb0add82eec2d76177b057d879043ca20cd10f18624461802911105dd876ec570191118fbd82bec18ce1e670f2882ef42f7a1e3105168d31c3fb9ae118600821f537c2b01105dd87dec15f60d8706338799c2bce1731059883345b0221e410f2885aec10f61ebb063d87bec3bf61f07052387b1c3b8e17e70fb387d25c8220af16a0885ed44c160b0d06c1835e3a823) (ReplayFast.packedGroup 6 0x9b10ad885ca413ee17f7050782ddc2d321dad543887cdd1ee2b070f854c7ffd41520d3f0f1fa48a483fda0a98fde821f43c6609337020ab4a489d661076194acca41b460ba30b7e877f4193acb2926f69e17da912233133f995eeca136e0f126839586b9653f3290f56b24a3e6531ead43146cca610fa0933491494e7d2c52b930e194c7ffc11fe0aff054fa48a41b1e169d79106b4a63ffe0c1d7a58a94a411fe0aff7910a48a41b1da529843e824cd8252b93106d182e8c2dfa1dfd0ed6b24a63fc60b75061e858b41a4e1ebb0ee38339cf655c1298ed683044d01609bb0add82c9d1c5292290427b8bc31c53087d04998368c1746715ecb14f8bc4152616936f788213b0c53087d04998368c1746178f340e82dd4187a09bb3385858b364530d7f48f8858fb24531fff054485a9568521ed70be78237c2f7e0c7f06bf858fdcea21e9d65c8832fb68531fff7c148267c13be1eff0fbfa20a4127df8298fffbc0a43e9e0acf061785cbc3d9e88298ed6b47c3e0531fff5af882bfc3bae0a9f056f878fc10020cc90fffb81041a46785f055f93e5d79621e616a4488cc5e3121de1340585aec13761dbb0f5d856ec177608fb048387a1c148e0b470f7385c1c190e094705d38281c3c2e501b5b84b33243bde86c90bb7afd242cb61e5b04ad82d6c17161f8b06258252c2d961dcb0b5582fac2b960b3b0f25822e44902165963648355416cad6c906c48328413020a0904ac835a43b5e0aa90f7882145ae021745731085de3ad930801046482b0413520d70e364c7f953b1186c9d56487f959592a40905c5824ed3b11aac9d964b2b262cb60b8b0b559027b6593a40905c58362c17560d6b58c49199c13560c4b0ff5835542eca0ab95ff873326100208c97020bbf05c992684b44b87932611921fff702085dbd7e92165b05ad91a7c1716094b0ee5832ac2d561e4b61a4822e4490268fd060a83314cf2e0ad8dfa4c7f84d01616bb04dd876ec10f61ebb0add82eec18f608fb048387c1c3d0e0a4705a385a9c3dce0b170b838251c140e1e170fb39406d6e12cd4977e08205586930d5570208776487ce08b9182985aac2dcad8a0e6a4c332412661fff0ef7b46250892a44970a482d5411aa0b150b8a82aa412e61ef105ee8254c2e8a2c6304b49ccd43cf21ed8f0a4f0525fd1208b8e0a4c576534920b8b06c59069c10fa1eab04d5856ac3f160c4b0b2582f6c3fd61edb0b1dafa253e121df104819844c14499a498fde821f43c66e0410b6585aac17d60adb0eed820ec49020d554f848240c510608830b818780c1866161305e985fcc144a09b30ef885b9450a5a4498ff285a557f1184498fde878cc12760d3b05c587e2c2d560adb0eed820ec3fb608b91240a7c2418fa088335d09d2c41865bf89846487ef410fa1e337020a0e242bb2dd8905c585b2c2d560adb0eed820ec117624814f848240c510608830b818780c18660bd304058289413661df105799f9cc1b118389845c85aac1716dd8986c5a06233b1308c90664821f43c660933702087de43c2a161504d9828a41ae616a904b982aa43ba61f090f9e8289524421dc3069c7c627c08267ded8c4c5cb5ed61d1898fe58592c2b5608b9714489203031368bb7f44f81055d11be89f0208355416caf6895744c26ac18961edb2f537da2611920cc90fffb8104117224813b8f859643b5ee28906c4876c4135217450514835a41552d7010428b9884a53de2898fde878cc3b960bcb0be5820ac17161f8b06258252c2fb60bdb0f6d878ed4111d4898fde878cc18560a2b0b158f34cc5fa0b8b0fc58312c2d560adb0eed820ec3fb6084b04ad822e48ccea089cf84831f41106170306199d2c42c259f098fde878cc19fa0d430f21bf0841865b7098fffb81043daa1755598488cc41856162b317e82e2c18961def0b558212c12b61ea545106cc261002e04167048596c3cb6095b06ad82d6c17161f8b06258592c12961dcb065585aac3ed60beb041d87f6c2c56176b0f25822e44902a109334f82d6413020ca1061c836241b0a1f8506aa96384b94da109840087ffc2ede1ea50ef791a7cd1fa8609333382b639c131fff450485dbc3d4a1def7510a1824102a1dd911896182611920cc97020877c42fe20a290b54b888415518a09f02085a14174a1f45520482e2c1b160c2b05d5835ac127646670f55826ac3f160c4b0475832ec3fd639995ff89b87c1571a4098fde8772c2d560beb041d9199c117224810bc585d643f160cfd0ae58350c18720c330fc282e141b12226105046ffc6100208c970208362c13960c2b233387aac135615ab0fc58312c2c9608eb0ff587f2da7e2f3f10574828a42f620d890b9082823e7e3e0414a1091583a7e308c9066487ffdc0820d550bb2823943eca1daf0514835a4155208510698825448ac1b5f1843e824cc1a46e9f1767883075c5e20a03054985a4d21e2173ef4f8c295c1aae16370fab945bc2e5ad1f1864ebebc323e31ed7067b87c7dade1c1f1841a85d5c12ee17df477877bc6ce56681ccf78c5b3d1541eef185ceae4c5e8e2681cc778f1184173a0c8edb78def8d6361d6f18fff85bddb76217bed378d846d0de1c6f1bff5a88830de30d375d787ebc6d63eb930dd78c583d15421e0f0eff87ffc2efe16ff052fb7685d9e2470ac978d1c2dbb41e2f1e230b9d4345e31fff0f1f8797c1a7e163f05bb85cfd0ee1ecf18fffb8104b656b4f11a9185bfb69e3087d0499b810551e20a03054985a4c2ffeff813c2f85cfc5b9e90f0d478fddc42beaa5b147b8b11853ca1d0f1861bb0dc321e3572b5c98783c7c082093b059d87cec17160c4b04a58772c2d56084b049599e2b1ee3cb9116e77ddc6ffd60d3f068f858fc3eae16997db89e09b0ee39e517db8c3075d6e2db71848fbfe0418bdeb7186829b36c127e1f5749b8b16842d4a62aac9b8f81058b42168b758070dc618020cc90fff82104188216110b8887c4411520c970b2b82f5c106e1e37049bbe5c5ece20c9d046b7e5c61a0aae710b96832b411ae8e310f30ac5c312e3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa01905eb85bfc2d16ff810b52be0a340330d23059bbeba30033092f45507ffa63ffe15d70b7b85efc1afeafe9e3f4833dc2f9e175f046f831fc12fee6e90591b1ba38fd3080155f487a042c5e0b2f73748348c195dabe98fdeb0fa411fa1f9f05efa8fa4167eff8105ff68fa62bea8828e1f4c20051bd20c81052b8355c2faee6e90591a20a43ead8de98fdeaa7a43efa15f704cf8277db3d20b8f054cba7a5dde2093eecf4fa7a575d215fef4f4ffe042bfda9e9f8f48587da0a2e6e8f8f4e07a5c3d2c1e90591a5ba3c3d308010b40b07a61646e6e8c0f4c2005ddd2168173748348c2c1deee9fb74820d4107e168b61547dba7add2882917c875ba7cdd296e9d37487f7bcdd39ae9657469ba6154adae8e374c5dfc2d16fa68fd74c297dbb41bae98b45a48a3b5d3168b7b5466ba619920ca906cbb43c395d3e0414eb48222c2d160a5504aa88a8c12760b3b05c58312c3b9616ab0bcd8212c12b61e0f43b4857d4195e6cdb060eb9da42d32e8e90499859cc3ce61fd70efbbba83d1d3d1a90499a43a581d20c7305398203ddd4190e98b3b8787c11be86a0e074c20041192e4a10458832c43f6e0cf76bb4832b53f8215ad1c679667baed317371a7183623ced31fff0eeb87bddc94187698fff85bfccbe60d370effb0da5c6d20c1d517885dfc9dc20a5f6ad0a4bc3c6d389b10befb8bc386d31fb70b3b833dc101e882906bb675a63ffef9690f98859dc19ee1ef70efba15a41aee1dad54389d565a0d18569ffc08583bf2d30c01066487ffd7cd20a410f948225c156e09f70bfbb85a5ff021e0ef0b4c2ddd50e21f370652bdaa43c1dbe69849987ffdccd21673047fa59a41a7e1dad683482a943bfd9669ffc0877fbccd3da690be78237d4562fa69d914a48a42efdda698fffb51a5a0d2e2690567830bd40821ecf543883294121de269a85bbb1a41aae9c690fabaa1c4194a0a96ce34f810485d5ec69e634ae1a545e1cc698afa82a9414be0ca54978751a7c082172d28b7b21a56de21dad7434ae1a7ff02c6f1060eb0ac3d0d3e0413df1ad9c390d31fff0617a81043b5a1ecee834c7ffd1f529ba9045b87d3c159e0c2f0f17a81043d9ee9a95438a48a4121d8fa9840087ffc3e020a5706ab8775c3faee9a97fc0a48a5a182a871054b66ea7e75216770f0f8577ded52e9a8f9d4c7ffd3b520c1d53789b36d1d52f6a90fdb87bdc3bee080f68f8676a63ffee5a90fdb87bdc3bee080f0b07bfe0598e28ea8f2d4fdaa43bfe9ea90b07a66a43d3209974f78666a614bee9a98fff85bfc107e17ff48d4b7aa5a353e04125b5646a63fbe0caf7f54832b5c0825c16ff54f8bc4183aa6f0ef54c57d5a3e19ea98ad687ffc19be09ad511063aa78182f6a98fffb8aa4106a1e770b0f85d7c19be1edf0eef85a65255215f50ad6b4aa4183a091d04478e33dc001d2a98656953b3255388290b2f78aa7ff02eca96154c7ffc12ee0adf0aef8797d2452c1f0f654fd2a42dee0a7f4914ac8a3e9530c01066487ffde152) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1657043b8233c183e0a1f0f8f8327c3d3e179f6db8857d5bea2d1f0fb4cf5c64183ae69904cbbf463cd330cc94d4c832a416ae0c3761b88348c166d9a998600833243ffeb499052087ca4112e1e7704fb82fdc181e8c990afa82e743c1e1f370b4585a941a0a0d237a546326616ee0b233ff56d2663ffe8f19624c82c4d64320cfee24cc7ffd51321f7f066f83415cdd20d230b7f6a2679c32ff19704cb4264171ecc18e84cf30641a0ad9e8f04cc34155fd2084f5d7485ffbfe330b9d578c824fc2e7e2f917bb86bc67ff0217ff590c63c6611461edf04ffbb063ae33087d049987ffdb432a31906018228c2ce61e73061b85fdc3dbe09ff047fb446598320d0573748348d25e1a319c18c820bd18318319ee8cbf4662d9e1f2f5a0c7746618021fff628c829043cee09f705fb8303da2321f37660caa1c416edc5198fffa44643efe0cff066f82b7da2320d8f660c87ffd79620c110f1f744661512d418c88cc30055c320c4105ab878dd86e2ee190591aa1c411adee19e90c85a5b5c338e19670cc777d64318e19843eac86414060b130f7f83415cdd20b230b9faa1c5a432084eed0cc7ffc2c22089704cb8775c3fae1637590cc34155fd1d2198fffb506416ae1e770b6785d7c19be1edf0eef834151bd1ec1986829057dcdd1cc198682b07a318330a7f0682bffa368330d05400c750661a0a80196c0cae0641146083705fbb67a37033981973747606614feffe8cc0cea0641a461e0ed40cd057c3ffe) (ReplayFast.packedGroup 1 0x7ffd0b321e9906cb82adc2e9e0c2f0f1785cbd64318599846487ffd63321f310be48325c196e1ef70efb8203d6431b1998fffbda642f4a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 124)) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 47, 65, 77, 86, 113, 145, 168, 193, 207, 215, 248] := by
    by_contra hno
    have : (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h47, h65, h77, h86, h113, h145, h168, h193, h207, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b23 b32 b38 b43 b56 b72 b84 b96 b103 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
