import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,true),(37,false,false),(3,false,false),(35,false,true),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,false),(37,false,false),(3,false,false),(35,false,true),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(55,true,true),(37,false,false),(3,false,false),(35,false,true),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(55,true,true),(37,false,false),(3,false,false),(35,false,true),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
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

end Packed34Bank.R1


namespace Packed34Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,false,true),(31,false,true),(55,true,true),(37,false,false),(3,false,false),(35,false,true),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,false,false),(31,false,true),(55,true,true),(37,false,false),(3,false,false),(35,false,true),(59,false,true),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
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

end Packed34Bank.R2

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43432789794823)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044522893318) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301653))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57728185999397)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 64325255864341) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135801968418967))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 64)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 1630279) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 56630151012359)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 57729259970569)) (.fork (leaf 57730333745161) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128107132035271))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 1663051) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 52232104534031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 134704470319301) (.fork (leaf 121510330671253) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (.fork (leaf 65427317923927) (leaf 52232775720983))) (.fork (leaf 65426915254343) (.fork (leaf 48934106488855) (leaf 65426915254295))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 66528440148023) (leaf 69826975162455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4538823) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4538835))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263388508236)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 16309141582)) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 1925235) (.fork (leaf 738254851) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 39033669476355)) (.fork (leaf 40133852209159) (.fork (leaf 40133852209157) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 23641312026627) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 87420906365063) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 17044108140551)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 100615985488007) (leaf 122713866717087114120544390))) (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 127550160291368085293949090) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 61026049810447) (leaf 105015105904783))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 34638307680279)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 106115288703145)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 12953526433) (leaf 54431396159491))) (.fork (leaf 55530236715013) (.fork (leaf 47833655336967) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 42336231399437) (.fork (leaf 141453323896930263274913940) (leaf 65427317907479)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))) (.fork (leaf 139103053717661) (.fork (leaf 144476007398866557538582734) (leaf 53332690018385)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 15504007331)) (.fork (leaf 64328209031237) (.fork (leaf 134705812644067) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 148706731317236538923385004) (leaf 148707174052606756504830124))) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 139104664461493) (.fork (leaf 140204310323383) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136904835801273))) (.fork (leaf 68727732084829) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 154147487882384119948886206)) (.fork (leaf 4260105) (.fork (leaf 4309257) (leaf 4276501)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4227365) (leaf 4243763))) (.fork (leaf 4276533) (.fork (leaf 4260167) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4276567)) (.fork (leaf 4325725) (.fork (leaf 4309347) (leaf 4309357)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4276599))) (.fork (leaf 4325753) (.fork (leaf 4505987) (leaf 4456839)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 4424093) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4473255))) (.fork (leaf 4506023) (.fork (leaf 4489643) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4456887) (leaf 4424129)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424157))) (.fork (leaf 4506083) (.fork (leaf 4424165) (leaf 4424173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4424189)) (.fork (leaf 4456959) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 13690830859) (leaf 13825064971))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 113260972589096) (.fork (leaf 11275231272) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543273516) (leaf 113261241024556))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 112162400469046) (leaf 13691150412))) (.fork (leaf 13825368142) (.fork (leaf 192) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 36 (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x30e0d0e828740438383b060e020e8207400383fdb83fb01fb437da0bec03ed877b037b40bda09ec01ede1eec0eed037686bb02bb602ec1ced0676813b023b700760fb683db40ed836db05b601b6875b035b7c0ad812da016d0f360736c0cd834da0a6d01360e36e0c6c046d0436801b07eb60fac07ad0dd682eb00eb7876b036b40b5a09ac01ad87ab03ab40d5a1aac0aadc0558395a0cad02560456c01583e5a0f2c072df86cb02cb4065a1d2c0d2d814b024b4025a1e2c0e2dc0c58345a0a2d01160e16c1858085a082d00160fe6f07e603e686f341798079b0ee606e6817341398039b87b303b340d9a1acc0acd80b3073341998099be08cc00cd0fa683d301d361b4c0b4d01a687530353702a604a6805343c981c9b03260d26829340498389bc1898089a084d00260fc6c1f180f1a1b8d05c601c6e1d8c0d8d02c68263006361e8c0e8d03460d46fe0a8c028d0e46832301236088c008d0f8683c301c370d86058680c343a181a1b02860486804343c181c1bc0c18341a0a0d01060e06c1818081a080d00060ffae0ff407f50dfa82fd00fd61df40df502fa04faf807d07bd41dea06f41af582bd00bd439ea0cf404f5c11e801ea1f7507ba03bac36e816ea03750eba06baf02ba04ba805d43ce81ceb033a0d3a829d404e838eb831d011d410ea00741fb583ed01ed43768176bf01da0eda836d40b68136b00da0f5a83ad40d68356b82ad00ad4396a0cb404b5822d002d43e6a0f340735e1b340b35019a874d034d605340935009a878d038d7031a0d1a828d40468386b061a021a820d000d7c3fa81faa07d50dea05eac07a83baa0dd502ea04eae01d41ed5076a81b506b560ad402d50e6a066af026a046a803543ea81eab03aa0daa82d5406a83aab83550155412aa01541e5583950195434a814abfc04a838aa0c55022a042ac00a83f2a0f9503ca0dcae0b9403950eca836501656099401950f4a83a501a5786a502a54052a1c940c95812502254012a1f140f15c0e28362a0b15018a0e8ac1a280a2a09140115f0f0a070a818543428142b010a0e0a830540828102b800507f941fca07e41be582f900f943bca0de405e5e09e401e50f7283b901b961ae40ae5017287390339702720472803943ec81ecb03b20db282d900d97e1d640d6502b28259005961e640e65033286990299701320e328319408c810cb00320fd283e940f48374bc1748074a1da506d202d2c1348034a1ea507520352e1aa40aa5015287290329604a408a500520f92f83c901c94364a0b2403258749034940a4a09240125c3c481c4a06250d120512c0448384a0c240425e082400250fe283f101f161bc40bc501e287710371702e204e2807143d881d8b03620d6282b100b17f0e620662813141188018b0fa207a281d143688168b80d1075141a8a054409458051079141c8a06441a45e0a4402450e22831101116084400450fc283e101e170dc205c280e143b081b0b02c204c2806107a17c1d080d0a1a8505420142c3908190a048504420042e1f040f05038286c102c1603041d0506828141024178041078141c0a06041a05828100814380a0c040405c1008000a1ff907fc03fcc37f017f203f81df9f837e017e413f201f81ef983be01be435f20af802f9c39f019f204f9047c007cc3ef01ef207790dbc05bcf01bc0ebc835e40af012f300bc0f3c839e40cf034f3829e009e438f20c780479821e001e43f701f73e07b81bb905dc80ee076e60db805b904dc806e07ae7075c035c86ae4157005730e5c065c812e022e7802e07ce41e7207381b3982ce00ce43a720d380539c127002721e39071c031cc3470147202381c39ff061c021c820e400703fb307ec03ec86f6417b007b38776037640bb209d801d987b603b640db21ad80ad9e02d81cd9066c81360236600d81f5907ac81d606d6705ac01ac875641ab00ab304ac00ac879603967c0cb034b20a59012c0e2cc18b008b20859002c0fcce0f9807990dcc82e600e661d980d9902cc82660066787a603a640d321a980a9980a607264193204980899c01303e320f19038c0d8cc163006321d180d19f81460246402321e180e19818606864143202181c19c183008320819000c0ff4c1fd00fd21be905f401f4f0ef406f4817a413d003d30f74077481ba435d015d380ba073a419d204e808e9803a07da41ed00ed3e1b680b6901b4875a035a60568096900b4879a039a703340d34829a404d038d306340234821a001a787ea03ea40f521ba80ba980ea076a41b5205a809a9c03503d520ea903540d54c155005521ca80ca9fc0950115200a90f940794c0e5036520b2901940e94e0d2805290494804a078a60e2806290d14828a008a7870a030a408520828002987f203f240f921bc80bc9c07903b920dc902e404e4c03903d920ec806c9f0d64056480b243990199302640464803243e901e9381d206d24169203481d49835201524129201481e49e0e4806490d248292009261c480c4902248212001270fc407c481e243710171301c40ec4836201627e098801890f4483a201a261a880a89014487220322702440444802243e101e1303840d8482c2406103a13c1a100a12090900840f04c1c100c121a0905040104e1c080c0902048202000261ff00ff103f80df8f82fc00fc43be20df005f1827c007c43de20ef006f1c35e015e202f10e780678c09e011e200f01f71e0f7007710db882dc00dc61d700d7102b8825c005c70f380738819c434e014e301380e38831c011c7f821c001c43f620fb007b186ec02ec407621db00db1c0b60136201b10f580758c0d6035620ab101580e58f06580258822c401603e630798039886cc416600663874c034c40a6209300131878c038c40c603463e0a3002310e18830c010c6083000310fe883f401f470de805e880f443ba01ba302e804e8807443da01da3c0da035a20ad101680e68c19a009a208d100680fa8e0f5007510da882d400d461d500d5102a804a8fc02a03ca20e5103280d28c14a004a21c5106280228e085000510fc883e401e461b900b9101c887640364781640264403221e900e9181a406a44152202901c91c19200922089100480f88c1e200e221b100b11f01880e88834440a20122300880f08838440c20342382840084438220c1004118204000443fc01fc3c0fc037c20be101f00ef0c1bc00bc209e100f00f70e0ee006e10d7082b800b861ce00ce102700470fe00e01f6107b081d806d860b6003610eb083580158704b000b0879841cc00cc30d3005308098438c018c3c08c010c200610fd007d0c0f4037420ba101d00ed0e0da005a104d0806807a860ea006a10d500550f80a807284194204a008a1802807c841e4207201b21c164006421d2106900290c124002421e2107100310f0d100510808843840184302100410800843f801f8381f006f04178203c01dc183700170413800383f0f60076081b043580158301600e608330409801183803007d041e8207401b4182d000d043a820d400541e094001410f208390019061a400a41012087100310702200420801043f001f0303c00dc082e000e07c3b001b02058104c000c0c3d001d0206810d400540e02801c81064081200220600801f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38e98470827841b0130e9860087c8418c217b1050e82f7c3fbe2b6994b485be41a36171b0615834ac2ef60a071bb04a5a6100222691bb085dec19f60c2b0f958346c2e5630689934c2b041b01226984008201c140e0c2b0695820ac2e36306986c082b0413f13fa986898c0c4670137a9866485d243e920c891fe04cea63ef23a890f718ba2475522ea90f4f886a456620e0490d4c29646d422f889754c7ad4182a25710f2f4eaa617fa39291d248c4a414b22b2906e385f1c1c8e1747052b8375c2dae0843191885f0c6e613b298615859ea565336a11aa48db446f113d29861582cac2ef60e071bb04e4a6188621291894cecc41c092129860082ff414b23bc906e385f1c1c8e174705238295c1c2e0843063c82e8c2e821ed9059087bbc145a0a1305f68f44277930c0105fe8da84459217b9063c8368c1c3e37d1051085d04148e0b47072385d1c19ae0bd71918828f43de522c985fe8210c12ae0cc704638d624143a0bdf0fef8304c16a63d11040387bbc185636d106cd8c0427a933589041e8f1026a930dfd05dc8f6841c3e17b11508828743e061fdf1fe887dea7493080106fe8208c2f7208790f818387c3cbe1f7b071587eac17360d5b12784be262db237898f778f44477130d1305ef4ae2610860c790ba048e2617b60b5305958381a6b130c010bd887ec418c2174110c4c794448621eee9744c300419922c890f5a4ea2618020cc90f5a85e8c62122c898be287f141c3e1eef05dc85ee46da23d01070287e9c10ce0e4706a38291c2e4e0b670ba0879443d620e3106628fb42621321b1070f8e7c464121eb51d98895c47ac20e049904c30043d6a0bfd1d98828f44ae23b7107028797c18f20da3060a87a7c1bb23bf18ba08afc6148e0b4711f8c391c2e8e0cd705eb897c664621ef29cf8c37f452e20a4307218350c10023b3112b8838143cbe20f1061585eac1b36095b1278c95841a8a17650f5082f4241e31e9b0b2d82a143d4a28110f774edc618020bfd175888dc61086166116b8c295c6ae33a110ba4495c63f72087917584a5c666620c2b0f4d85bec4f6220a10fbd838ac3f560b9b06ad895841a8a1fdf05a8828742f620dc71e808391c14b20a57192849ec61bfa0b6304118308c14462eb105a287ee42f361e5f069582d6c3ec921b185dc85ee45d630c0105fe8ecc4147a0e051ec88210c2fb217c30ba08291c168e0e470ba38335c17ae2f319918827ca6e631fdd04f949cc63ca20d849d98c28f454a12b31841e8a94266630dfd06cd85dec3e060c23049182d1272630e470ba38375c1bce3e31991887fd25c630e0704ba82cac17b53a318bd4838c45221323185f987f2c2f960c4a9618c8c043cad343187238371a48630c911a6889d825063080705a94c0c66a221e849018ccc442e813fd1871582e6c602137d18f5882d441a8a0d9b05cd830ac1c5608070fbd8354c16a637a106c987f7a43a317470f2b4fb462f5217d506c24db4618020bfd0f6c8276465a317411168c210c118e0cc704ab4d34617be0c070689838ac13361e849068c391c14ad3f518bea831125ea30cc90f588371412a22b51855a85ea266a31f0311a8c30ac2ef53d5186fe87a6c13360c2b071585dec180e1f0306a985c8c542136518415830ac3d553a5185028a94668223a909928c20043d6a0bfd0be2895841a8a0b4505e88594c3d420a850f77827642db208430f4f821e476221e5e9ec8c300419920a570f2b8255c1c8e174706638371c144e08a704638fc4275230c01066487e9c18ce0a67072385d1c3e8e0a470b9385f1c1a4e3f118ba085d243e920c211c884ec46182a17649588c7e9c14093311852388c461c8e1fa69e88c2a1416a6351184cd838ac180d39118b788d08252230cc90b9385d9c2f520ab505624d8463e920a571d08c391c144d2a118b498354c168a080706158366a68231fa71ac08391c2e4d28118b6c87a7a6023093905dc895841c3d2fe1860087ad417fa17c50fe28387c3dde3d21137085d04118e0cc704ab881841c0a0a0504ec8db862f7208429370c332417720c31050287ac440c20951052b8795c1c8e174705138229c7ec3174917b0c22242f5137619350837f24ec31eb50f2887bbc17be1fc519c04f5863cbe0c1505ec87a7a4ac31eb50be28364c1689316186008371c2f8e3d01072385d1c148e0a5704938319c40c217490fa482814124216610ba04c18618f208429030c2ff42dc608e304214de861bfa0d3105ef8387c182616930f814f68618620a3117508387c3fbe29a186cd8364c18563ea184038354a5d430b5111504da863fda0bde9350c354c16a60a93060987c0a45430c3105188387c3fbe0d930fa24e2862e8228a185dc8281261430e470523482861bfa1fa3053187c0a6e430cc90f2885c843d6216f11190c38c42f513d218600833243f4e0c6705338391c2e8e1f47052385c9c2f8e0d271ac085d243e9217410b7887944684317a90ff487ac2704308c906f9824f41a7a16fc9fe0c27c42f512fc18f5a837f43e0617230f7c827e4122a0ad89ee0c23241be60e0b0485824a273830bfd04e1828e263830c01166087d24124e0d270ba387d1c2f8e09170fd8838841a592cc18600830841a4238c18fd88c5041a5930c186008b5042e920927069385d1c3e8e17c7048b85ec414c2092c96a0c300410c21e611ca0c5ec4125a31418be385d1c1c2d3e4185fe8338c2ec608429320c30041b8e0a270bd8821842e913c41852382d1c1c8e174706e38289c114e20418ba487d245f030cc90fd885ec416d21fe90bd44ce063fda0d1305a94f60615c61f6304214d60618020cc906338299c2e8e1f470be38349c2e921f490430822243d62228185b485ea2790317f91640c349c69031f4705334920617fa0a4704638391c198e1fa704ab8381415c608429d80c5d042f520b471180c5d1c114d3d0185fe8371c2f8e0e470ba38295c18ce0e050bfc82a8c2dc608429300c3004199217110f8887ac2440308c90f7785fbc1251340184008232410560aeb06c087afc1251) (ReplayFast.packedGroup 6 0x94705a38231c1a8e1747066387d9c114e095704218310c2d8609c31bd48797c491a0e1f04928f104143a0bdf0fef881642eca2855045c87fa42d623b590bd487bbc2ed20c449246c34e4718a17649446c20ac2e560c2b0f958201c19f637609386c300417fa2b0d85138389c1c8e0d4705238295c158e174104218862413861ec30b908d83618020a4716024e8363e422ff51ffa82fb42fda1fdf05188353470ea3c7504928add41c3d3ff59ed08cfd25feb1eb5050a8797c2d122d711f204cfd610020bfd16ba82494164a0e1f0f778add42e923c7505138249c1a9a1fcd072385d1c3fbe0a570be38364c108609b106a98310c192208071ea88321418561e591dbac20ac1b012b75840485a243cbe0d3913aa4b5d6199238750fe68f1d411123e41052b8795c1c8e174706e38289c114e1eb1114087d2278eb174906b08289c1c8e16c69c3ac300417fa26410bd88391c2f8e0a570ba38210c124e0e170f6185d243cc20c2c9adac30041992172518b08da8440c20a570f2b8f6441c8e174705c08289c114e2fe10ba48f68411120bdf0f58898d42f5120b5988a87c84766a1e6f0b928e942766b1eb505fe82094486a1e5f0b4485d24144e0b2707238331c14ae0dd704eb8d8d6546a0842931ac324412a22de8951ac2fcc646209f30f79828cc17660c4a921ac7ad4142a25550ba487d241012177119ea8318c3cc609631a6a4cf5617fa2755069c822e41c3e0925186082fb4143a0bdf0fef8816411ca1f3306598d35418860843052b88fc43cad34d586fe87c0c2ef60c2b0b2d8341c3fa617f104d287a7a4eab08010bb28256c1ab60c2b07158346c1456375892aac2ff4144e0d2705938391c3e8e0cc70bb38295c1bae091704eb8210c18860bdf0ff68a2547b423594942ac37f41a7208b9070f87c0c76b209250bbd87bbc18562f5104038224c1aa5359585fe82fcc646209f30f7982f0c14661f3306968312c143a0bcb06e587f7c6dca1f65069c8387c124a0dc4944ac20041bfa0c630f8185dec19f63231061587cac13e6165b0b9582f4c16660d810f4f835643d493115860087ad417fa3ea515288f644140a08430f378310c104a20651ab285d043e8231c105c682fb4143a0bdf0fef8f3943cbe37651b7285d943eca08090f9985d2473cb0a2705938391c198e0dd704eb897c26dcb0dfd06ad881641c560c630fbd87c0a79cb22b9159c8a4642e4e1f2707238351c182e1fe70ba6838b26ecb080106fe822e43e721f0306c08f59619f62d658f9585caa6acb0a4704a382d1c78820e4706a385d1c143a0a27060b8335c3fce0bd70ba482ff457e2323104f982f0c1c5a1f5d0ba64819618021eb5050a824543cbe1e9f12d285d04168e2ec516d2c5d1c17ae323092d2c37c463820b8d0fa48287445713ea585e282494164a1725070f87bbc3cde23250b9c88294564934a585fe8231c5d8a0cc704ab8210a414b1e631998823e418561e9b1dc482a12564b0bdf0ff68ed62464b0c0105fe8a894144e0d27072387d1c148e0a57048b85d0410860b8d1b7c834b2544b0c01066485d243e9208091de28e3142eca1e5f0644827c42f5208a70ba382d1c58093bc58600833243d6a0a15048a8797c3d3e0c890f78837c4760131c584538231c567217409762c2fcc148e0b4715f88391c2e8e0bb3066b82f5c18960a3304f94e31610020dfd04ad8356c16b60c2b0715834ac1a361f7b043585e6c4ac20d4505a282f441142169304fc885163cc61f029f22c300419920bfd049c8d014720a3a8505e282494164a172506bc8387c3dde0da705d385e9c1c8e0d4706638289c182e09470f938595c102e17490fa485d0410860b8d0b788bbe41a5a17a9050e8bd62750b1eb505fe8cea47b221e6f04218209456f20a15048a8797c3d3e2305051382c9c1c8e0cc706eb8275c49f12305860085d243e9209e506f88efc2720b31051ec88f902620b0c01049285c941af20da705d38391c1a8e0a2704a38f0163e922c0585f885d02680b0c0105fe8598412c2174905138349c164e0e470fa38331c14ae0dd7048b8275c108624f905e282494164a0e1f0f778f9045df3092d1b7cc2f7c17da0a1d068987f7c4ac20d9306cd8c16412a524f98f5a8cea43cde082515bc824543d3e3e41191882ccc13e52b798600837f417fa33d90bd18318c3cc61f030fbd833ec1c561f2b05cd8356c2e560a3d1f1c8f6e42cc209610ba48289c1a4e0b27072387d1c198e0a5706eb8245c13ae08431918838b4178609f29edcc300417fa3d9104218d4e44d72174105238afc41c8e09e5109c49ae663820b8d050e8926445730a27069382c9c1c8e1f47066385f9c1bae091704eb8c8c41c5a1ef3043985d3256730cc90ba487d24191216f10bd44d4e63cbe0b790bb28369c10123570909cc289c2e913e3984008300417fa0da315f88bf642e821f4118e083604143a1fdf12b08387c2cf21e5f0b8485d925fb31e7918608387c143a25610fef4cf666ab20dc70be38391c2e8e0a470b9385f9c14ae0927070b8f904107a0c01066482ff42e921f490b3085d0463820d210b78828741c5a17a905d18bd661512174c9bacc27e464d216f89dacc37f41a2633811e888201c12b233509aaccda8461d235e904fc85be414b22b991ea482004143a0bdf0fef8a5a4194220590bb28797c2cf20e1f14d08958260b30c2b04034816612b60d5b0615838ac100e1f7b1bb04ae6610020bfd160c8287417be1fdf14b4822842d4221190f77820f47b22084306008dc642e821e5105c68df441c3e3899124cc2fc43e91389985138389c1c8e0d470b9382b1c6e41371985238251c168e0e4706a385d1c144e0ba7045382de4107a37a8948cc26242fba1748908cc37f4670209590403830ac1576177b0f8182a4c3f7a0aec960cc33242f621fb11ac483244128e0b4706a385d1c174e08a706bc838c42f52095105ef8b7a67f521eee9af4c37f41a36171b0615834ac2ef60a0706a982d4c65d21f03060982f7a65d30a930b4987f7c1c3e34e9850e834c42f61)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a13061587cec4c2616bd0f5e85ab416162b0305438261c3dfa0e2b0f958206c2d760deb0fb6824a4146a3a429309c5bf43cda0bac9509c23241be60aeb064382c2c2d7a16fd0b3e879b412520bad0b34832ec2e960b2b0bc34ef8e11920dfd06f98828c19222a0313fe859a410a21fa90f3485e4414fa081f04fe833746ec60b0b07098254c100e0c070615838ac2ef60b870ba58390c3e06086314b14dd8e190e0a870b43830ac1c560d2b040385aec11f609530f568f3f252c70801066487ad41bfa0e1304a98201c180e0a070615838ac1a56082b05558226c1b36095b0bbd82e1c135609fb06c0824144142174b05e98390c1b2a0b6304918388c14461745044f8b70c11be2bc30508832841c2a0ae5041a8e28c1c8e17270bb3898b42f5138a386b38335c6c5a1f849051c23243d6a0dfd06f98a70c1856080704a98290c1c2624230585829f42dfa1ebd0556833b42d761ebb071582cac2dd61f7b0623824a43e060b351a11c288c13952423854385a1c1c560d2b0b5d823ec79fa0aad13e1c7ef42df93bc384da835a257871f210fd082024153239ec96e1c36e43e6a0a051d3e85b1253870801046487ad41bfa0df3057587fac1576177b06438a90c12a60c07071585fac107608bb12a182c2c2d7a16fd04fe831b42cfa0acd04a1824a42daa0d690be085a324a8708c90f5a829f43dfa16fd057687af412520b351d21c5e742fd12a4386fe837cc14860e130f8182c2c1c460a7d05764a10e10020dfd04318598c3e06177b067d830ac3e560c6b0b95822c4196208c112c1c7d841b01398386fe837cc15261e930b2987c0c161609430b5e831b25507080106f987aac18d61f3b0658820442d422b030b7e85af42d5a0b0b0fb682a1c76070e2b0b5d4ac0e11920dfd06f9859f43cda09290f75837ac1a561f2b047d8261c3e060b0b04a185af417592a038464837cc4ffa0a7d0b3e824a415d60deb061587cac100e098717fec254c6ffb0e13058549ff62dfa0dad0b568254c19da3dfd9f5e8201a5bfb0c870b43830ac1a560c6b04958977419613efd856a82a125dfb0b3504e54dbf611921eb5049488ef42daa277d04fe4f3f654fa0dfc967ec388c3e0534fd84648354c68fa0b6d04c385bf43e561e6906f5824a24efb0dfd0b2985d2c1ae60e4305b14f5f6100208c9046882b4478b9397d86f987a4c16da0b0b1f3ec26f42df92e7d85dc87b14140a3a7d918885d9a54fb08ed04a98388c14861f02963ec31ac1161347d86fe837cc1aa60b53054987a4c50793fbd86648226416d21f4893dec232413fa0a6905244cef6138a089e91dec23241be60aeb0643896f6703a09289cdecd0c42f6129bd8f6e8e8f2637b233d0558486f610420d809f5ec30ac15752ebd8f92833926d7b0c0106648305c122e0e470fa38291c2e4e0d271fb085d02717b08890ba44a2f647ba30bd8415824ac2e560c2b069587cac100e1687067d8a1b2467b08a104584f4f61002082b06438360450da08a1101e4c4f618fa087d151e4f8f63e8e0d26971ecdf743df9363d860b898f6614217409d1ec7ef43df92a3d849482c2c1bd61f2b04c34b0f671d208009a1ec23041b01243d8b498264c507b1f03040982c2a407b08b1048387cac3cd537dd8464837cc15d60c8718ce824a247bb08010bb085b841b0135dd97b085d024bbb0801057082d841b0131dd976e887762e3208990bd44bb76180217490fa48798458092add8b65825d265bb0acb058548b76164a1725040f8a87419dd24dd8fa48e3761a8e0e26946ec2d9c1a8e0866906ec388c14460b5c97aec59ec1856177b15568d17256bb0c6705024cd76147a0a991eaecc3045bd92d5d8b3d835ec18560b2b0bbd8321c1c0e286c9f2ec32242e912e5d862487ba43df9265d860083814140a0dd90fdc85d0278bb092905488360268bb0dfd04bd835ec1a560b2b0b8d8381c7b392f9d86fe829ac3cd60d2b0f9585c6c120e3d9d84fc837e416a60d530b9187d0c3e05319d8f3e82c2a433b1e6b124e4fa76100208c90bbd823ec19f60c2b069587cac18d61eeb0b958927619620ab10b48826447659209d8400837f41056177b06438a1b4140e0d2b0b8d837e413f21e5904ac8360419721f02988ec59ec1af60c2b059585dec190e0e07150ecaab450d9321d8ff682dfa443b09290fb882922583b17410518890761a9a1eec9c0ec26f41615281d8464833243d6a0b510498823142f5209350fd4824a267db0cc90f8c832642f512ded86008f104638217409cf6c30042e920a2706938391c3e8e0a470bf38245c695a17409976c3004184209211676c211419ea17849276c7ad4178a1fc504128207c19de2f6d8f6c838126edb0b5306a98284c1226336d86fe837cc2d2609931ab6c7c0c161608fb069585a1a62db0e450682485b611921eb5070c824641251266d857587bac1bd60c2b069587cac100e08fb04c38a1b270db08690b524a1b61bfa0df305a98354c1426091313d6c7c0c19260b0a95d6c2b7413f933ad8503834ac2e353dad86158346c1bf135ad8f5a85d542cb209750f6d8376c18560d2b0bbd85c6c2df22aad86fe8318c428922ad8702830141c4a17789a56c36342d3a3a2c9c56c38ac117528ad8b3d879ec18560e2b069d822ec115a086c9d96c24a42ea20d809996c36442f59232d8b3d8f4a41af52d2d8fb4822726a5b0b2b06bd494b61a56097a9c96c31f41251292d8b7c82a841bf1212d859285c9418712e2d8bea87e126c5b16f504f9498b61c6209c49d16c38b41a5a0a1d0ba6488b62e4a0e049e16ca8d4646209f3059985a7a705b16f50b324a0b6144e302d87238295c7c813fcd96188f9025f9b0cc704ab8f9024f9b0c01046487ad41be61f95042a8315414aa1eb706db87c3c191e1fcf061785b7c3dbe0e3f069f82cfc2f92080b1f22882d42f4635b50f3782094741a354d050a8797c7c820a570f2b8255c1c8e174706638289c6389354d860082ff4629a2b0d0ba44c53618020cc905fe820246d42270d0fa48d8341c8e0dc706b382fc42e82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd70f6b897c2468f16bd13e14f51e3dfa0a7d0b3e8e11a4a8f1f6313f54e51e189632310b5a87fd2428f1fc306a38355a5c8f09d907024d91e10f6167b1a234e91e180e0e07071582cac18f60d7b1a23c36f42df9244785d085fa2708f08071d83830ac4779204799c387ad27f0f0b9504f887d2411d20e2706a385a9a670f0a090bf482574146a1eb29ac3c29f416152587850485fa2730f0cc904a8835fc2fbe17a89f43c2324627a0df29b43c30042e4e08a7072385d1c3f4e0b4716354b21e1bfa081312ad82d4a710f0df304038ec1c185616bd064382c2a6e0f216d0f7e49c1e1c560a869d83c201c1c0e0c2b059582bac1af6216d04fe4941e40d617269c83c37f414fa09cb0f9182bb27c0f2c070fee8e5aa6c0f1eb50f3a885b4700e0d529903c7bf413fa3c07843e8dcaa580f39fb0fee8e56a480f0e3306254e01e60b20aea9403ceca43df9300793d58801e3dfa09fd0b3e8dcaa6ff71eb506fe879d442da095306a987bac14860d2b047d87c0a73f70c01066482fcc1c7a1f3d065e8212c12ee0caf061f826fc17fe088b0b45881ec3f4e086705338cb6c1c8e0d470fa38291c3cce17670bab8235c16ce1ed70ba0879443db20db10f5885fd42eea0af506c285c14143a0bfd0529888ec11062b3b06e18214c17ba0cf306e2836e418e5207b860087ad417fa0e05050289fac6da21ed9049c821e43d460ba30f8f85d043ebe17c5061a8251c1a8e089706f6823fc2fda0d9306bf8af6c12a6080706158226c1b363a9a985dc30041b8e17c7072385d1c148e0c6716354acee18020bfd04418276449020e050ba08319c14ce32db0f2885d1c3e8e0dc30be387b5c3d62323b8bfa827ca44770a5304338cb6c1a8e0b570f894e0ee17fa36d104218381446220a5697edc59ec100e16fd0f368254a57b71eb506fe87f8c18260e13196d83814140a27eb1b68824e410f21f1f041187d7c2f8a0c351ccd4cb6e18021fa704338319c1c8e0d470ba38291c16ce17c70ba0879443db2386a93adc37f41be609530f4982a4c1616372b0f818956e1c86174a9cadc300419920bfd05f98f06c2e820a4704a38391c1a8e0dc7051387e9c182e0cd7061382e5c18ae0e0505028db4410f20da305d18afc43de616f3065487a2c2fea17b1130d8b46a73371f0319b687dec11f60e2b069582e6c15363a9b848282d1255370df3044d8366c190e090505858264c1689389b86f9822b4155a0d3b0b9d830ac165608070f438254c66370993058548c6e115a0c2b069d4b46e1b1217489a8dc37f42cf61e7b0615838ac2ef608bb0f818304c10d9261b85be828741c5a0d7d068e8237278370cc905f9879443db20e0504338cfac1a8e165506aa82d9c1b0927eb8702828142f7236d099f5c30043f4e0c67072385d1c148e17270be38b5aa63d720a1053185dec18561fdb0f9d85a3417592aeb852382d1c118e0e470ba38331c19ae0bd704ab82ff417e62bf1191885ecc1b6609f30421828cc1895236b84f987d1c3dad2d6b8ba08cfb43ca21eb09cb5c300417fa0bf30b6987b4c143e16f3066b87b5c1c8e1f4705238299c58d72f6d0ba04d1ae2e8217d904214e1ae188a0af50f584c1ae14ae08429035c391c19ad3fab86a382b5a5f570e25069285bba4f570df30b3d835ec18560b2b06438381c5ff935ab8400897cc485608d105688ccac14fa096d1b958f12c190e168704c3830ac1a561f2b063587cec12560deb06c08f5f42f5a16c105584dcae11920df30b5e87af45479332b8464837f42dfa1ebd049482bac2dd61eeb0615838ac1a5616fb040385aec11f6095310508290c155a0b63071185db248571eb506fe837cc2e4a2d8b1e2585af43d7a0b0b053e87bf46a960a4305568cd2c185616fb1b65834d41c6a089f046f832545b8536cb86fe8f32c1c4620cb0bb68ec0c2dd53ccb86fe87c0c16c61f7b0f39838ac108e09ca9065c37f41c460a2319f98272c3d760b2b06234cd2e1bfa0abb0bbd8b3f42ed9354b84648254c100e0c2b057587e1c125209d104f48227c13960d9516e185acc11bd3c4b8400837f41be616fd053e825b416160e1304a98301c1c56083b045d82eb410da09431ec5c37042d192d8b84008300411920dfd064382a1c2d0e1e8704c3830ac1c560d2b059587cac17d61fdb0f9d8201c3f560b9b0b5d824ac11f6169b06f58254c14860d130f818207c120a0d9504918388c67e616fd0b3e825b41252280b0f90828043da2089f1c05832444d6617410f6c888b451ba2cec9c05c5a342f59280b840087ad41b020dd10bc882d142f5a09b50be0835a267e708c90f5e82ab412520de90bb6497ce10020c010464837f41be60d93054987a4c2ca60b6d06b68227c2dfa0e250b5e87af416160c870b438261c18560d2b0f9587cec125608fb06f587c0c125209430b68836543f5a0d81064887d043f22081f13598b9f42e81267386fe8218c2cc61f030bbd87dec11f60c2b0715834ac2cf608070b5d85a1c77661e930b298c94a77670df304a98384c16160a7d0b7e82ab43dfa0ccd0bb64a6ce100208d11ebe836043dc20ab09b59c252c4f8526b385238251c1c8e0d4706b387d9c59671f8506ba82712496717310b9282dfc47a6167b0f3d835ec18560e2b059582bac3fd60abb0bbd8321c11760b870703836547c662a4304a94f8ce11921eb506fe837cc1b260a930f498594c113e1f0305858250c1c8616bd0ba582eb4136a16d50f36824a45b8617e905848237a47a708c90f5a837cc77c60d93054987a4c2ca6089f19298ee4c66a616bd0f5e82c2c190e0a8704c3830ac1c561f2b0f9d8206c1bd62b030494836545b8608df051a82c242fd1335386f985bf42cfa1e6d043687cec11760cbb0615838ac16560aeb064387bec2f0e36fd05854c94e1bfa0df30b3187c0c2ef608fb0615834ac3e761687058585af413fa0acd13094ee4e11920df3154985dec11f60c2b069587cec2df60d870b4382c2c2d7a16fd04fe8ac0c2cd2277c9549c23243d6a0dfd06f987c0c12860e4306ca8b70c11be) (ReplayFast.packedGroup 6 0xc2b041587e1c1b0209cb0fa087ccc14461f0306218b8fc1bde1f37060782b3c103e086f050f87fbc13de16ef17d58365457e2305f1c504b8fe75be0cef059b87fdc16de0aef0467823bc12de0b2517ef827d46462366f101fc5f5c198e0aa697efc332417e639df0bd48a07c1b8e17c7072385d1c1bae16d7136f4e77e17e6172705538391c198e0cd70beb89b7e480e08f29d6fcbeac18020cc905fe88d7c5cbe090d0686831dc1b1e0ddf05df838b4182e0e17072385d1c2e4e17c71c0f48d7e18020bfd0bcc87e64145e16af04d787ebc100a0d95182f4b97e19923f9f194f85aa43d521e4f0ba78383c1b2a305f0502836e42d66170e982fc7e9c4e8e0a669fcfc3004199208910fbb85bdc116e0d9514cf898045b3f17c71c9385d1c2f722b5c94cfc2ff42fea17750f798335c1c8e1767052b8db841589329f86ca8f87c713e351f049f8927e41ce091e9c4fc7bfc3e3e27a716738f81c3cf20a05053385acc3e8e1f5f069382a645a3f16890ba44d47e17fa0bf3160f8278c1bc617e31ad54f87e17fa0bf30b698e5ac153e16f305dc87b5c69020a04960fc3324683f3da713d38e07e2f52281f99f6825443d61201f86fe85bec100e0953052182ab46d952bef901389ff4100e0c2b14e14b7be3d6a0df306898254c100e3d47061585df4190e332b058582cd410020dfd06898254c100e0c070503830ac1c560d2b041582bac3fd6089b055d87e1c133609fb12a18272c13a216d10511834141b023ccb0fc88350c2d092e6f867485ea26cdf0dfd134b8893c682e176f17178a6bc7f6e386f06158c15a70df08c906f982bac3fd60abb06438d6bc161616bd0b7e8f12c2cfa29c306c8824a26b5f0a7d12a182b44665529af8400823243d6a0dfd0b3d879ec1af627ab0615838ac16560a7d041582bac1576177b064387e1c2fd6166b07038254c14862a430f818cd2c11a20ad11ebe8288c155a0d81049482ac413960cc11de14b8be100208c90f5a837f41be61e9305498594c459e167b0f3d835ec18560e2b0595820ac15d61feb0bbd8321c11760b870b358381c3e060b0b1cc185af43d223d7d06c88b21c1b020cb104948ac0c136a32cf865085fa2459f0dfd06f98953c3e06094307218efdc18560c6b0f9d8201c7d8e16bd0f5e8dcac16160ad104588b7f43d222a8292a7c5dec3ef608fb0615838ac1a56081b0b5d87bac2d0e21e712638cb1a449f08c90664837cc4eee0d930f4982a4c2ca6328f0bb7835fc2fbe2aad19f685dec11f60c2b0695859ec3dd61687058589f0c157a09bd0494833a43fba17a91cc385f547f0d328f86fe837cc6a1e177b047d830ac1a561fdb0f9d859ec2d0e0b0b0b5e85bf44c262fdb15818250c10da17910b464d43e19920dfd155687c0c11de096f06378250c1c8633ed16fb8efdc18561f3b04038fb1c157a372b067487f74601f17a90bea825447f0d2ff784218dfde646217b30f794efde1be60c87150982c2c2d7a335296fbc37cc17e6167b0f3d835ec18560e2b05958321c11760b87070382c2c73060a4b0b5e83244590e1eb105aa8371c3f8e0e470fa38375c17ce394693bbc7ad41bfa36b718db8c9dc2cf60d7b13d5830ac1656089b0bbd8381c120a2aad04a9831bc14860d3519984c9de11923fb71556831bc48ae0ac90b3e82744540638270b7e4fede2ef61f7b047d830ac1c560d2b04038f8dc103616bb042387bac2d0e29b79d9b8254a636f176f155685dec18563e669b5bc29144c6e177b0fbd823ec18560e2b0695859ec100e081b0b5d8211c3dd6168704a98f8dc782e3b37846487ad41be60e130585829f44a8616fd0f5e8cfcc12520b3511334f8de7c2e1efd053e8c01a4c6f2aad0477825bc2ede33ed0fee8300411921eb506fe8e15c185617ab057587fac15760c870fc38ad5c1af627ab0595829f41c0e095305218a90c3e06082305118272c13d20e3506e8859bc3e4228d70f58879442e820b4716d28d29251af0bfd06e385f1c1c8e1747052b8375c2dae363495abc232419920df3122b833a42cfa17a90b7e8cb1c12a216bd04f487ac416160dc70be38272c1c8e17470f998375c2dae25f0922bc7ef46655385786fe859ec60af16fb04038254c14860e130f818388c3f7a239699cbc79442e8123978464837cc2dfa332b0f7e8809c155a09e90bb68db2c2d762707058549a5e3d6a0dfd06f9838642f6a0c7510b682bac2dd61eeb06f5830ac1c560d2b0f958201c1b0e0847047d8261c555a176f13ad8384c18261653058587c0c14fa34229f0bc59ec13fa0dfd06f9837ec100e095305218959a782f0dfd1333837ca682f2aad14b385dec11f60cfb0615834ac3e560c6b0f7585cac42cd2be785fe82fcc182e0917072387d1c14ae0dd70f6b8fb9c108521e79173823227dcf0c4b1918826cc3de526e7860082ff4169a09a31df848b9e15a2397d04944b39e17fa08431c1d8f49c14ad28e787238375a61cf29b314214839e19920bf30f2a8355412de27a71f0382ee4140a3a7d05624b59e2cc608630f814959e12960b129cb3c2a643d61296795568f59447b921679c53832c27ccf0dfd06f9859ec4ccf0dfb04038254c148620669133c2e7413953c6785f98295c3cae0e470ba38335c17ae3fa69033cdacc16253fa799188312c1b661ef293d3c5f1c724e30bb0ba3831e456b93da785fe85c9c114e3687072385d1c3f4e1e5707028281413b230609353c7ad416320ad114538201c1856082b057588f74714f3d7d05584a29e68fa0c870b43830ac1a56167b04958d3f447ba0ab09993c5c9c6d0e3d27872382ee45621352784f98949e1a6608429c93c2ff41b8e17c7072385d1c14ae0c6717238210a744f0bf3050287e9c1c8e176706eb837142d6a0c4a9c13c5af4538630591013c7ad41bfa0df304a98ccac14860aad0f818f3f4144616bb0f5d838ac16560a8706238bbf416153ec786fe8bf6c12a60bad05498250c3e0532c786f985bf42d7a0b0b0f498950a498f0c6b0f9d859ec11620d91150182a4c2ca62b0293a3c391c3e8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f30f49829f4139616fd0f5e820cc1252526106c082acc3f3a0b9d0f8185fa467e60c8d0bac82b0ac7a3080106fe87a6413320d9905cc820bc195e1eaf05d7834043e020c030b6e8a6f4b42208c906f9824a42cfa16fd0b5e82b74daa20bcf2fa887be4e9a20b0b0643830ac3d560c6b040387f8416a60ad106d6822c2e9a31e9306a98201c140e0c2b069587fac3f0e09ab04e587f843f3a0ad10bf457d461be61f4f352887b8c18560d9b064387e1c4ac20b0b0b6787a4c1c4a0db904e5828143e66305eb6a8c7ad41be60a15060a82c243e9e09cf0f719854416161e930b5991182c2a30c870543830ac1c56080706ad8ce042dca0ccf0f9985b6460be222cb528c25ac2cb6175b068382bc4112a1fd305d257146144e0b2707238331c1bae09d7191882bcaf0a30aeb39f090142d0a30a990fa4521462df21f4f11a385b74cf21405186f982bac1bd60c2b0f958201c130e6fa0b3c8c23243d6a0d9520c887a4c14fa0d530b7e8201c3d7a0c2b05758366c3f0e0929059a8272c168a1f330b67838943dc6305f0b5992504179d419186f982c2c190e0a870615838ac12d6165b046d87b6c100e0d070b5d8354c67020b5306c98333c2d9e2fab0fde85bf43d7a372b055687f4c3dc660910f6a83694537a0af0b048c23243d6a09750f52827a4146a09cf0fb682f3c2db2178d06dc87fe460be1fb3137f54c461c621eb0b188c37cc1a36171b0615834ac190e0a0706a982d4c3d2637fcbc88c23241bfa288d31f08dd84100e0c2b057587fac1c360abb0fc39d0443e060a933508824a4b4231ebd13e15a8463d6a0dfd0b3e85bf42d7a6c61059a94984139608a315b45d04611921eb506fe85ff48fc209290b3e85bf42d7a6c610f4982cd4a4c209cb15b485acc3f3a09b904e885fa28fc31ebd0b7e829f487c16be18bbd92184e7c30c2b07098a0c2c7c37de121f0c8d1cd8c17de18400823243d6a0dfd06f985fcc3d260a7d24308354c2dfa080706038281c1c0e1ebd0615838ac1a560b2b057587fac15761f8706558336c15f60b0704d587d6c17b60929059a8272ca4c20d812c708304c155a1f030f9185db2b1c348e114de9038291c30dfd045987c0c191a6660a070c20043d6a0dfd35b087f042d660ab30f8182364112a4e6104ba5ad863d6a756104ba82acc1bfa1f03064682b0c9cc20aa524b05d5861bfa0ab30f81832341586083306529258615ba1f9d05ce85fa42eda0ad10b568304410414e61841987b543eb20ac2b330c7ad412e6167304ba82b0c11b21f590f6a54986100216d1122382bb2f8c31efd053e8801ad8c30df3243082c2c6ec230590643511861aa609cb0403830ac3f0d486186f985dec11f60c2b06958201c2d0e6fa186a993e863d260b0abbd0c37841b0157a18400837cc2f46267329508aab418c61e630bbd823ec18560d2b0f4d87f6c3e760807054d85a1cfd423fb70f498594c161616bd17ed8984c7b16086cbf50c7ad41be60d1304a98364c3d260d05058585af415aa16fd0f4282144560552a186fe837cc7dfe089306c987a4c1526165317178801c19ba7c211aff8310c12860d4307218efdc185608ab0f5587a6c3e7626130b5e8dcac2efa0b0b067482a1c2d0e1e870715834ac165616ab040d8246c3f76092b05dd85a6c1c3a0d05249083654e2414921846794202e2430c01066482ff49f8217990fcc824dc17ee0a2f0b57830143f4e0a67072387d1c2e4e0d2719f685ea413e21f48be10c20041be620a10bbd823ec18560d2b0f9d85a1c161616bd19a98bf6c4c260dc118f55008618020cc904b8835c416914fc18600833241bfa0bfd06f9829cc6bfe0c4304a18350c1c863bf70615822ac3d561e9b0f9d8984c157a16bd1b9585df416160ce9054385a1c3d0e0e2b069582cac2d56081b048d87eec12560bbb0b4d838741a0a508106ca94304121a0d0d0b86831dc1b1e0ddf05df838b4182e0a1707238351c2e4e09970bd4827c4113950c1860083324fa82097106b88793c2e9e0e0f0b9282d248e830bfd05138349c1c8e1f47052b8299c108617b905025f50617fa0bf338a08278c2fc6178b0fc587ddc3d0624b305a88d6aa92830db905025c5062e4a6140a8a0c5d5415096141a9209050618020cc905fe87c4413520da90b7b822dc848217b9042182a6414ae3431130054906b30229bd3a2050906140a3a27053387f2c1c66236aba20c20041802510106c0830443e82540121c087c7c3fde2d9f167382a642f720a050fd38299c1c8e1f4705238349c2e821f49061885dc43d620c91041050e06bd026d81124f827badb030c010664932042e82341f0b7782ee4b9015981840082ff417e61ed31f0f87b74a202540106c057a0610020c012880836043e8254012940827bc123e2ce70618880c44a8d52818600932042e820c612e40c281415323b30a640c2ff4148e08c715f88391c198e1fa704ab82814e1030da304215420610020c0105fe833bc166e1ff705b782bbc11de096f0637824942d3a1edd05ca82a64a2020d81230087d04186217411ec88291c128e2bf104218391c1a8e1fb305138309c5a3551018400828042da2084d0684828443f42175d0bf482d94157146018400836041822540104378ca3c2e4e0e4706e38289c3d621f49064885dc4104154018fc885a12c8030bfd0b938229c154e0e470ba38331c19ae1e570beb8bfda7fff08010f5a82054152a166f051a8302415ca17e904d085ae26bff0dfd0f8182d8c2ef60c2b0b7d487fe3dba1efc9f7fcd9fc2dfa167d122b49bfe17fa1fa70b338391c198e0a57068b8f5fa69ff0d9b05cd87e6c10b60c2b071582cac3e5608070b7582a1c18360c4704dd8a6da7aff084304c6838b26aff0c011b68885fc4902339698bfc2ad4703d217f87028a3741b092e7f8719827ca6cff0dfd06f985af45bde3fb71edf8c01c1616177d064382a1c130e2bef0615838ac3e5608070b5d837ac12a60a43167e8cfca7b7f0801060087ad41bfa1f4b053e87bf466560cdd067482cd457de0b5104e885b44403e) (ReplayFast.packedGroup 6 0x9b52ef482d24101217e8af4cc21b41ada08b0a74cd78242f46642905ca9ea628d330995069b5ea661bfa0df324748340c2ea61f53046982b4c121608f7057b8253c169e17af0b9f829fc17fe1fff0ffe8280c3fe652e9051e820048a120e2b051582eac2dd60c9b04cd8796c19b6083b045d900647b82167d0b7e859ec12f60d7b05bd830ac1a560b2b0f958386c2e36166b070385f6c12a60d9306829c8641b02168d0b68831b4e5d20c51357482a6414be5a198b9985fc4bbd21f48b90cc20043d6a0a0122749506418da1ec1046082704d0315419840087ad43f8216c10be09a0661b4a0af90f6a826e4c0330a3504ba5006610020cc90fd4917a42f220c6d0fe085f041b4a0a5f0b9985fc4bbd21f490bfa85c6487d309f3128385ea2bbd30a2705938391c198e0dd704eb8bcc28bd308010600823241b02168d0f90831b410a208690b348307c134a0a5f054c827542e6617f13ab49d0a43e916ae98f5a85964a28172e991ee832c2a5d36ce905b1827ec1a56097b13e15b3a64f86097b06958221c2dba1f72a274c20043f2254010fe0831b291d34d690fd18258c14c64c890400837f4181a17b70b4785b7c3d7e46090f9d822ec18560e2b0f3d8301c2dfa09fd04a9829f41ae63bf6a6b4d65a44f85756986f887f64cad3096522b4c7d24f2d338dd0673565a6100208c90f5a837f41be6167b0f3d825ec1af60b7b0615838ac1a560b2b0f95820ac15560aeb0ff58386c11360dbb0bdd85dec2e0e0c87065582eac133608bb05c3826ac2cd60e070bed930248c12095325049d22411260d930f4982a4c18861e6304a18350c1a0a0bad063685cb41ada1e6d0b368324416162c8705aa826d42daa08d5056a97aa4120266a90494833742fd20e1d0b2e82c243d655ea98400831445c5e0cb10b8082042cd5308010464824043e821e910494833a42fd20809070e82c2417fa0bf32d94982a4fa5209e30bf185e2c3f161f770f2787a0c49660ceeb054c300417fa090d068682dbc163e0b5f07169ccc48e530d1706638599ab6530c0105fe85e6410b208cf05678beac42fd7d2985fe82fcc8c5259290f6985d3c15de0a9f04928f87ab25361290527823bc3e3e09253a20584a6bc520a8f2a14825babc534629351487fdc1c1e4021049291d028c530b37045b8249482816a298600950a414de0c6f0bf882a64124a2df705a4830c4e853263d0513550a65f564380b214c200411921eb506fe837cc102a1fb53ca48380412020b010fa09bb2499120c4306468798c1c860d432784879bc2f2a0a5506db8323c185e1edf061f838fc167e0a3d13e1879ec1c56099b045d9500418da1eef0648834944f4e52811cb357b26715a0c06b764c37f41be6175304698334c1c16090b0b9f82ffc3ffe1ffd050194d24147a450907158326c133627c30f5a825ec1af60d2b0595827ec1c0e0b6304a982454142a0cf906c98297c19be0c9f068285fc43e6a5401054c82494183e69890fa454d2616e609fd1d83859ec3cf609530615838ac2f7608bb24249f022f2930dfd06f9914241c560bab064d8266c107608bb054382e1c9812460928c485d4c11a60cd307058242c129e173f05ff87ffc3ffa0a030b46820f4175a2fdb061585eeca0920b731d838254c90931e6d0b3685972a0931eb513e1825ec1af60d2b0595827ec1c0e0b6304a982454142a0cf906c9879b42cda175d052f8337c193e0d05040485fc43e6a0a85054c82494183e0b4934c4c2754144e393104935462611920dfd06f99322412860e4306a1831b4175a174b0b9689f0c1af60b2b07038254c3d260b0b052a87b24150a17310628532264f86748986fe859ec1af60c2b059585dec1c0e4108a444c37cc100e0c070615838ac190e0b870ba582c2a9e135b0905d6822ec1c561e7b1c1094a82b6130df30b968bf6caf420c2b0f3d835ec190e0e2b059582e1c1c0e174b3284d3e8412a545098f3d89f0af2130dfd0f9d822ec18560e2b0bbd8301c82131f0305498254abc130b53070382cac1af627c2ab04c5b941129660984a78f7028c13080106fe830341c1a0baca504c23243d6a0df30fca8215412e97c09840082eb41b82086ca604c2004119209110588821b288131725054c8ecc444596809845c85ce42e6970098f5a823542d4960098f31838ac180e0b52aff8c20041bfa7c61066e98cc42f4657a10f4c826641b320b99071b837dc105e0e2f065787abc175e0d010f808300c120629bd37785e7c611921e5b041d822ec160e0b870b4685d2c18da386d06195bbc62dba0df305ca85a7415ba1fbd0b7e82af42d7a1ebd3fb882c2c190e0c2b0f558346c2df654f105b15d3c615a20cb0aa78c7ad4d4e2091504e785fc42e66727107238289c19ae323b0fa45fdc611921f4b0f498d3fc9f627e7112b0931c42d9e5f31061582bac3fd60abb0fc3926c41252254304e58254c15a21f330b598281c60be0bcf06959ccc41356171b0fa787f8415f17e71846487ad4166a09290575830ac3d560d1b0b7d82d8cd4e30af90b9887f82e4e30c9706eb8247464620c9d04f98feac132d4c718f5a8958412ea16cf0f6d9fac4185649b0b438c2fcc148e0b47072385d1c19ae0bd706258c8c45cfd4fb18f5a836d43f6a25610b6787ad4fd6249b1061585bec16c6091504e785fc42e660a990fa48289c1c4e0e4706a38325c132e091d064e526c615d61feb055d8321c3f0e3b36bf58c232412a608070603830ac1c560aeb0ff582aec3f0e0d6b04cd8796c160e092912a18272c15e20a850fe9833a416a21f33066782e94144a09cf054c8bf7c2fe21f4919188a39c144d5f3184b58596c11b60807068382bc412a61fd306d28344c3da94b31a9988219ae6630e2524a054cc61a8e0ce6b198c20041bfa6be131889e144bc6279110b4c87a6413320d9905cc820bc1c5e0caf0f5782ebc1a020c032428578c63d6a0df3040a836d43f6a63d1144698f846ec21715048a8201c180e0c2b071587fac15760c870fc382bec160e783111a382c2af06308010464837f41be6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd22329ae6410da0d6d070e8811a88cb17e10b669619618a20c6cb432c7ad4162a0af906b182f8418a26f98bfd2c23243d6a0df32b9285e543f2a0855052a87adc1b6e0c8f061f838fc167e4da50f3782c54e70a235121c2536963d6a69a5070a825d42fb61f2b05bd8a6f2d34b1e5f30d285e8c465a29bcb0d2d7a941c3e0d933b5257a963e6a0e2506dc9ea92ed4b0953070382cac1af629bcbd52c7ad41bfa29bd0f3d82dece912232d071587cac1a86099b0bed82a1494121eef068a87a7c2db209d50ffc87e9c18ce0e470ba385c9c1bae0de719188cfb43fe95725846487ad41bfa0df33b1297364bfe2167b0f3d9d224465a79390615838ac2ffa0943072185e8c3cc617f30b5e82bac3fd608bb278489eac12520bad04da8ac0c1ada2586bb12c20041192091105889089453795a2586f982aec190e0b0b0f49829f419d9422586fe9d224f27217fd0b5e8d46ae84b08010464820548f8a0c8105408344416220c2905149ff141b2a0d36bfe2d5f142d7a4c09045d98024f21157c5ad7c8aab4c77147c5a5629ab14870a0c2b057587fac1c36095b0bbd85c1c8b8a79c50fe78797ce70a0c950f3751716152a175ebce2c23241252167d2ff8835ec16560e0705a98254c1b261e93054999b14152a0bceb362c8284555a1eb306ca8fffad58b0a9506af52b16100208c90f5a836543d2a40c504c087f3c115e09cf21c297fc418560b7b3c9c82bac3e5608d5049485f6cc03140c5ada290e14888a0c2b0bd1820ac2ef66b850fb7879bca9b15b45840087ad41bfa0df30606828341c1a16df0f5f82c0411020d9f36229f184a48a16bd0bbe99be43d26372b0585828d418120c870543830ac1c560dab0f6d87cec103609750fd685fa42eaa0ad10628549168c1216fd0f9d859f418563400b622c79ecf2720e2b0b5e822ec8c1144458f5a837f4870a0c2b041585decd70a1f6f0f37829bcbfe25cd93c9c9d224465a16bd046a85f4c12864f08b5c2cb0f4c70a7385a5048aab44711638597ae9b612870b1edb0b3d92824db0b38212ff8536161bfa0df3068182c0c3ea608d306698382c121608f704a787ff414060c0b3f02964e411924505056487af4c5094685860082ff41c4a0e05050285ee41772346ab142c7ad43f7a1edd14de8ec1c2cf6097b05a9830ac1a5617bb04fd8257416c60909058a97c1419bd40858b3d908e412b95f0586b2823243d6a1edd14de8ec1c2cf6097b05bd8254c18560d2b0f958364c10560adb047585f6c2e6a2c3d04ba831a41491450594de859ec18560aeb0bdd8f7042cfa1edd050482572fc0b08c90f5a837743e2a1f730f838221c18560d2b0575825ec3dfa09fd0b3e87af4125142058464837ccedb2093d055e85af43d7a7ff9340285d4c172a57f8b402dc014172a5ef8b802c33dc1a9e0b3f063f914e2fff317770b27838fc2f7e1fff229c55fe6bdf208f7057b8253c169e17af0b9f829fc17fe083d06649b9e42f463e4105a98295c3cae0807072385d1c18560a27045382bacf5f23dc10fa4833a47f815ef9a87c820f4f9f14ef984bb8213c137e5ff0b37cc254c7bfa176cbd7cc877419915af986f985dec11f60c2b06958201c2d0e6508be7cdd3e42f2a1edf061f97de2e9f37539347c965e412ee084f04df914e2d1f309b704478277c8a7150f9851b827dc185e092f229c57de6b2f20db7064787ad4dcf217a31f2087b8c16a60a5704ab879bc1c0e0e47066382cac144e08c705ed928242d3a091530dc85ccc3d3d5979a7dc939e4c2f20837043b914e2c2f37939373c9f9e610e2098f2ff85b9e6d27245b8a73cc5e8c16a608070703830ac16560c8706bd9bee43dfa169d343c8f90414ae1e5704ab8391c2e8e0cc7051382f5c118e4021383c5a1e6106e087731985c1e61be60bf330dc838cc18961f4b05855bee66b0e0df2a7dcc200411920c810540838441a220b110feb90ee4d27217a331dcd2f6416a543b98fde916e42f460b5336308201c3d260c2b3eec516e6f6724ab92ef4986e4198e09d70beb8bcc2c3730c01066482a9c2d2e0d97048e87c74193a0d8d04f885d042f5217191c5e52ae619920bfd0699838cc57ce58b904218295c3cae0e470ba38289c114e31dd279c562e6ae720cc7059385a5c1b2e091d279c89b9c17e20d8d044e53ce61c5a171d342855ce617e609d70beb8fb9af6736b3905fe56ce63d220ab0b59cc291c118e687115f88391c198e17cb04d98335c12ae3526ba9cc20343f6e1e8f229cd7fc4f27357d906f9564e63f7a6a38b49cc2ff4f8721719054491b642e920d3307198289c164e3c6707238331c10860dd704eb8dfdad4730add0fc6977642cba167b211cc30ac2f757c39866482ff4a0720d3307199900478ce17a904218226413e217b31cf287d22a0730cc9236c85fd4113243e8afecc79641ab21ed4a7ecc30542eaa0974abecc59ec1af60c2b05958321c1c0e6508a5ecc201cd8c20c2b0f49829f4fbb30abb06765776615ba3a3cb6ecc2ff4148e0b4704638391c2e8e0cc7066b82f5c12ae3231356c87bccd0e209f304d98949addb31765058753b663daa0974bb6cc7d3489b156d98ba38229c2f5146d9aef498b643d121748b56ccf60417f94ad9852385d02e5b31f39059c85cd2c5b30c011575977a478095cd9ba6c9d224bfe14cd9af64821b2e9b316632a6cc8cb4bfe164d9945089faa89b308010464833241bfa0df3274c826042d321e9904cc8366417320c37071b87bdc1bee1fcf0417838bc115e0caf0f57836bc175e0d010f808300cbfe2167b0f3d825ec1af60c2b0715834ac16560aeb0ff58321c17560d6b04cd8796c107608bb058382e1c1356171b0b358381c16a609530bd18364c3d2616cf058582e549f321f4f040883894df320c912fcc8333cd7323da713d3824a43f5217a90b8c94c42bf333efd0f5a5be662d1a0c6ca7ccc7ad412c60a3d29cc87ed4122a0c330ba55ae6611920ac93a7883142a73308c9057c87f84bd320d910f98824a42cfa1eb505789c024186609cf0ba585ccc2fe2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb52ab66c37f41be6177b064382c2c9412738506ed87d0c1a56171b06fc5f3361bfa335120a65b33618560c86a666c37f41be62f5d1c1092d343e060c1305a99ce14100e0c070503830ac1c560d2b069d8321c1176171b045682c2c1bf216bd066182eb2969b0df30bbd823ec18560d2b0f6d8201c2d0e4a091bfe82d4aaa9b0df9064285c6c1a0a0d2b07228281c1aa5714d846491234c29b0be90f7e50536bc9a1eb4bf26d6934d0995e4d868d87b6c1bf6080706fc825d416a6088505895693618020cc91f208295c3cae0957072385d1c198e0a2704538231c3e9217492226c2fc413e235dcac26d02143df9684d86008332417fa7b39274687d242e920bf104f885d041112558cabc6c2ff4144e0b2707238331c14ae0dd704eb8c8c43de62a350fd98210abb1b1ff50fea8312a9b1b0a27181693a32ab1b17a90b938229c154e0e470ba38331c19ae1e570beb90636646209f30699838cce5194e8d85fe8289c164e5de907238331c1a660e33052b9ca36ae720842a946c200418d60807055896ce419620dad066885d44aa1a0952a246c59ec12f60d7b0615834ac165617fb0b8d8381c13f20d5304a282e4a9e1b0801046496ce419620de90ba885bf41b02167b0615820aaa61b0ce13bd058c36164a0a1d19ae8f9042ec63d9105188e1d2aa1b0b9306c087fec1c560a2aac86c20042cf60d7b061582cac3fd6166b0bf4822c41942343ca706c5fc42e666568ab06c7ad41636171b0715834ac19b60ddb276c5c836100209f9056085be2841b09db05ed838ac16560bfb070382c4c16a5640d949682002881b1eb5288a828641c320919068c82c642f6a0c750b3a967d416a60807061582bacf7ea08f733045efd6100253f5064082a042eee6a74a9fad77d43dee1fcf0457885b2bbeb080122fa85a3c2dbe0b0104408d0028beb6675071f9a9d2b3eb17a3277a85e541b6e0c8f061787b7c187e0e3f059f941d29deb080106fe97dd413021e9906cc830dc3dee08af06d7834041806216d0575830ac1b561e9b0fed87cec2cf6080705428254c18a21e931b95821b418da1e6d365a82bf2beeb08013eba85edc2d1e1ebf043f82c0411023401061587cec100e460904a987a4c6e557d75a6ba85ddc11ee6a74a6bad99d42ea60af705a785ebc2e7e0a7f05ff87ffc172a0a3d05fe9bed4f67275d50513977a41c8e0d331835599d6d4ea164f0b7f91a52b4eb0c2b05755a9d684ea0cf706a782cfc1bfe4694a13adeed42f2a0db70647830bc3dbe0c3f05ca87d34107a48750bb189f3290eb1f4d2fda5c1d6111a0d80a83ac5e8c172a1f4d051e97ed64f9a6fb5bd9c9d754164e5de90663838ccae717bb58464837f41be65455066e833f411fa7335071e82cf43cee0d770fc78313c155e0a3f06df932d416a609530bd18364c1526171f049282e54d56a2aad0f8187dbc18863b31050285ee476e16ab586fe85dec18561fdb0f9d9f024175a0943365ac2b342d194cb586fe8201c180e0c2b07158226c1576177b05d58266c11767c09043682eb468020c51359a83414150a0cc30f8182a4c189a66f8b59ac364c3da20cecb99ac2004119249d505a988164d7c2631104038301c140e0c2b0715834ac2f760c870fc382eac11760b8704d5930248d2a08710538859c43ce2083704fb8223c3d1e084f048085c04172a0df33bea82c2c3d2609cb056e87f84a06a17f70b9287b8c76620a05049c895c4ddb1503586fe837e413f208a30f818256419865864bbeac5d2c17a66dd506fe87d343dc61fe10bfb837e413f208c321eac7c0c11460ca30bae5b756bbd27b393aeadb9e43e922edd05f8827c4163a36bd071652756100208c906f985e8cb8aa46950438829c42ce21e71041b827dc111e1e8f04278240482aa17f305ca837f414e668d504039222418560e430bdd85dec3e060a23071185d72d1ab095306c982a4c141e09253d9c87d34766265550bbd823ec18560d2b06d587a6c3fb61f3b0b7d8341c1b0e0a9b0ba58b21c4efa0d05061985a34d5d25864b2aac37f4555a1f030bfb8310c8d0a0a051db8879e47b21415586f996be4555a17f705ca85c9476620a05049c895c4161e176504ad8356c18560e2b040382a1cca115c558400823241a220b113aca55156e0aa6855234a826dc12ee4f94b42ac223c109e4f94b82ac23241bfa0df3049e834f4167a50e5057e53e56100208c92b4a838441a220b110feb828dc3f6e7fc5234c9865416a617a33aca82af4187a6e78bacac37f498121f3b065d9e42418560b2b0721968942f0e174ab0cac201c180e0c2b071596894117616bd260455a568d2a0b953a4a51a5611920929057587bac1bd678510615834ac3e56080706c3823ec130e275aba4ac21c4106e09f70f47837f4147a5f15248a87ef415fa1e7b3a4493054f2715f1585f982af42d7a1f7d373c85e8c7c820b5336308295c3cae08070fa587a4c1c8e174706158335c17ae1f8719188312c13960e330f9982bcad22b2d6706fe52456465a1fbd057e54456100208c9210293614a02a16810f40831c414e21fc9041487ad4c82a1fb50f6e920541bfa09fd0f3d9d224f272232d260ac38ac1c860b870ba559056902a1edd04249605613fa68159296823aa902b16bd3c9c8a6f2a02b0801046487ad41bfa7ce50b6487b2413921ebd20f2826043d320b9906808300c12065ff10f3d825ec1af679390715834ac165616d504fd8381c16a60a7338f287d3416c571e58f5a82c541ac679f0a0f2dd394bfe24ee50bd188cb29dcb1eb506fe97fc4b9b274893c9c88cb412860e430f3185b549e1162e58bd4880fc18957ce5ba12953942dbe1ebf3a72db114537954e58464837f41be64f65049e82cf4115e38212872c8cb43cf6748907158250c11760baca7b2c200411920dfd06f99fe943d32099906cc830dc3f9e0d0106018240cbfe2167b0f3d825ec1af679390615838ac1a560b2b0bf985af415d61feb06dd85eec2e0e0bab04cd820ec1176171b04fd859ac1c0e27ab049497e6416a6167d3432829cc16c6) (ReplayFast.packedGroup 6 0x27acbe01db9f414da083d3a015300e3d7a3e86ba01c7d34a2fa0c910400823241bfa0b25050e82544a9fa59fd05a98201c180e0a070615838ac1a56082b05758226c1b360d3b0bbd822ec2e360905045687eb410da1ebd049498df43e060cc30646990341b0159fd86fe8304ca1fa0c87054385a1c3d0e0c2b0715834ac16560d1b0fed87cec100e0b9b047d85a6c2e760d530f8182414115a1723064998df4e41a372b1c05553f619920d6705b38391c1a8e172705e397af2e1fb4cd905a9543f61be60bf30ff18384c170a0b0b047a87f543e960c4b06eb85f5c1c8e0cc706e38289c154e2040b1bec33243d6a0ce90bd485c9c1c8e0dc70bd882d441a621ecf0b49824d43e89497d85a997b243f59517d852982c94143a487cbf3ec2ac4b57a0cb0b73ec7cbc465a4ebcbb3ec294c2f461e6306318aab42ef608fb0615834ac3db61f3b0b3d87bac16760a99059293af414da0a1d0456916f43e1a4fbd243ec7ec4178e0d4705b382d5c1b0a2ced0fea87c4a9f7b08c9066487ad4192209510fd685eb43fc60e130f5e92fb412520ce9059a85ea412ea172705aa8391c1ace0b84a2dec33241a5a38c1060b8385c12a20e470ba385c9c2f8e5ebd8bd49baf6126217b0a75ed7fc43e5d76bd84008232452ce72e9055896af6b6720d911d9652af62e4e08a705538391c2e8e0cc7066b8795c2fae48bcba5ec30041992094104b8835c4172a4e8d06a4522f617fa0b9520c6542f6172a684cb05ec2ff47c820e2d04f987bcc1a6609a3042155cf613e22f60b39ecf9049d19473da0e69f4f2f67b08c90f5a8381c748e0b2b05ed835ecfc7a0974be9ec23243d6a0ddb053d825ec12ea73cd0b7e514f61be60b0b046487ad41be616cb0565825d46c8e7e3d84b485bf2bc7b0c2b0bbd8321c4f59763d84008232410d20cf10558836043fa21fa0a51ec23243d6a0dfd06f982d4c1aa61f43374e837e4159616cb0b8d85bf41a566bccac1ec37f41a360807381ec27e42e460d52b01ec7ad41be617f304059c77416a6080706038281c18560e2b0695820ac15d60e1b056d834ec15760dbb0bdd85dec2e0e0c870bf585c6c42da0df904fc94f34136a536cb8eec7ad41bfa0df304098352c12961f030bbd87dec11f60cfb0615838ac1a561f2b05f58346c3db616db0f7585cac1bf209f910b69d3769cda0974aa6ec37cc841a50dd05899282419260dfb386edb334161550dd86fe87c0c8c5a177b05a9830ac8cb94f5d84fe8ec1c3cf60b5323aec38ac17f60b12adaec23243d6a0df304a582d2c16a60e071c2382cac17b60d7b30a6825d2aabb530d0400595761c560c7aa2aec23243d6a0df305858df7415961ecb04b48b8c41aa57e5d8b3d9f1745eb96e5d9f20824b29cbb0dbd0615821eaacbb0c6b11a88be728cbb0dfb05895e97643a23e40ad2ec30ac1a5623bd04bd827f2a4bb1eb5048a828542d3d7c5d8615820ac47b96c5d866482fcc1aaa091f04f79117659da0a25342e56176172a705cb42ed5e741c8e0d66b82ec5dfc16fe779cb02ec2ff4152e1657048e8210c1a660a9cbbced7674f739579d86d385d9c16f20dc4bdcec3004d09a3e41052b8255c1c8e0cc705138231c78095d9d857a837d4f5f217270f938329c1c8e0d470fa38359c174e1f6704b38311416f20b05056285bbadd3b0dfd0fa18204c1bf256cd06158346af53b080106fe837cc2d321e9905cc838dc1bee082f0717832bc3d5e0daf05d78240c1bf20d1b058d85c6c18560e2b069585fec190e1e5b04bd82c2c13fa16fd07258244c19ba1ea506678273c2d2a7d1d06c985cbc1532630cbe8ec7ef417255d1d8400837f41be6094b248e87a641b5e0df905859b3341a35491d86f99b87413f20d1b06158321c90da0b0ab70ec200411921eb506fe837cc2e46094533f6837e41a360b1b0615838ac15d60e1b044d834ec157617fb06438266c17f60b93058587ff4dfda3dc1051a82fa413d209b90bd096fb2dfdb08c90f5e879a4aa9a0b12b3f6c37f43e86486d25f656fb63eda0aad0f9652fb61bfa356d06f954fb61a5608fab1f6c3124d02a1efcbef6c20041bfa080706038281c1c0e0c2b0715834ac1656082b05b582bac1c360adb069d82aec1b7617bb0bbd85c1c190e17eb0b8d835ec1bf209f91c1087a6414b269ad39d682324a8da0cdd393694db4111e084f0b278353c1b92680923168256416b2080f048785a5413aa17f1054c82c942e66096504738339c1c8e0d4706eb8279c7c61536da73685df4100208c90f5a837f41be60b0b11de85af4126a0a3504f485ba43e5a0e1d373685ff4137217a10fb69bcb2dcdb43d506fe539b6100208c90b7e82fa4125272d906c082f0413820d68b936c5d4c15ee0b4f0bd785cfc14fe0bff0fff9d1b6172a57acaa36c23243dfa09fd05f49a024cf5a486d8ba982bdc169e17af0b9f829fc17fe1fff05ca830f4af5b0a993f2659eb6477a462d04ac82d64101e65ad04875ceb611920dfd047b82f24d0121f0304ac82d642e6e0cb732d6c275415321695051e93832d35b1eb506f98302c19961ecb059a834d41c6a56acb756c5ec4125a3fcd19f655ab610020b893956826e42e0217a106d097cb2e55b0dfd0651832e4915942ad86008f1042f620dc70be38391c2e8e172704939e2b62e922b390b4485d02915b080104649fcb414e21e710bae5fcb63e125f2d870e85d72de5b08c90b9a82fa4e29a0e1d0b6e87acc2eb95b2d8400823243d6a0dfd0f4c8bd743e0616fd0bbd87dec11f60cfb0f5e830ac1c560d2b0f958346c11b61edb040d87bac2e5609f904ba824a4bfb20d8104d0836842fd1462d8400837f4100e0a070615834ac2ef6171b0f8187a641bf15c2d846487ad41bfa0c1305a98201c180e0a070703830ac1c560d2b0595834ec19b608bb0b8d82f6c115a0df904ba8330c16b21fad0b3487b52d79b0ddb04ba9cf3612d20dbca9e6c23243d6a0dfd06f987c0c5eba081305a98201c1c0e0c2b059582bac17b6097505a585b54725a16fca0e6c7ad41be60ddb0503825d41a96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x703386f487bf2a06778ad0600580cea5060800a019c7fd417660bd506255bf4e17ba0a1d07268abac98a6745322695ef4e3fba6dd92b695af4e18fa0a092c265cf4e10020c4905e682e84e0e97dd385fe85fd467da1727072387e9c19ae608305025e74e18a60decace9c7b8c3fed69d386648f90414ae1e57072385d1c1b8e08a73756824c42f5176d3b72983322ada70a1d2d699134ce8a6092cad69c3004129a0d4d0ba0836341a5a0c17050b8391c1a8e172704cb8cfb45982605ca269c300417fa092d060b8385c122e0d17072385d1c3e8e0cc70b938369c14ae0dd70be387b5c2cce33ed23428c8c42f620a050f79831841b461778aea9c36543e9d6d53854a8237a9aa70c0105fe888b4140a455384ec87b64571159538f5a837f41be617f3071a829f4f2725f2305218d7fadca70c17070b8391c2e8e17270be385ea467da6ebcb529c2ff417e616d30f6985bcac4a71f872f915094ef67a08353ef69ecf2d8a708cb06a95314e143a60e2ba29c305c1a2e0e4706638291c14ae1667060082ff42e4a222d2029c281410f21fb91a355be4e19ae49230f6b5de4e124a0ac4abc9c37cc16160c870b43830ac1a560807047d8aab4b07a0b53374e92fb2bb270a590bd25b64e3dc608eea6c9c33242e4e1ea7060c85ea28b270cc90b9387b9c2f5208b50ff25c64e3f4e0a67072387d1c1bae1ed71918833ca9d270bfd05f987e0c2da61ed304c585bdc2e9e0aef050f8597c2de60d2504ea85b647c3e0a4538095d24e17fa084306bf8f0b289270dfd04a98308c16a5689386c887af418d970938f5e85bf2a1270df304fe87bf4137a32dcaf89c300417fa090d06868377c177e1fbf0b3f8310413060b6f0f7187ad417e61fdd06ca838b4182e0917068b8391c3e8e0cc706d38375c3dae16671918827cc3de60bd30b99838cc173e0c4b047887d542f4a0bb3052c88ab2b4270969156e88ef29427080105589b04c15221ea106c05f04e14860952ae09c31f443fd6c13860e832c29827094b1bee5d04e11920cb105589870c3cd25814ac09c2ba42ea273830fc45c04e19ae0ad707238351c3cce0b6728415bf8e11920df3348a85dec11f648a30615834ac2cf61eeb0b4394f8e13fa0c7d043e896f2fbc708c90434859a417494de384318200411920df314219a4542ef61f7b047d833ec18560e2b069587cac18d6087b0b3d8201c3ff61eeb0b9582ac461ce64e30564837a42ea20cd10b7e83604cf065b3906de8254c2fe60b92b271c232412521e6915d65638e189227bd0f74824a2e1c71edd04849b10ac1c70e4d04965038eb2c60bfcbfb1c300419921711044882cdc156e1f37069285b6413aa217eb5b1c2ff42fea0df53d7c85c9c114e0e470ba387e9c19ae1e570702828143de6538304f95658eecc617f53d7c85c9c114e0aa7072385d1c198e0cd70f2b9e28aecc761a319189728c8d460bfd05138335c954609f3045382a9c166609330ba38331c3cae728cba31c2d1c5b4a5ca2b231c300419920bfd04868343418ee0d8f06ef82efc3f7e0c4104c182dbc173e0a3d07168305c122e0d17072387d1c198e172706d38375c1a4e1ed70b339ebe4646217490fa4827cc3de208650bd483224455949a3846385d02e3471fcb0499827cac3470dd705eb85f5c1c8e174706638289c168e0aa7255151a8e1c8e1727052b9628c95470c01066485d243e920df10f788d772b9470bfd05238231c1c8e0cc7066b8255cf147774304f95628e164e0cc737a15228e2ef608fb0615834ac2cf61eeb1b8357c8e1bfa0c231a1153c8e18020cc906a087aa43c9e174f3a5e56c8e11de0cef057782dbca6470a3d285e58c8e17e209f11b5e5f48e3d36099b0615838ac3cf66522aa91c244c2e9565238f7e831f43dfa09fd043e88ef292470e470fa38291c14ce265ca091c244cbf317e23906e837f2bc4708c9057485ba4b21a0cb0ab11c200447ba2fc10f7c9688e13820ab0b511c20043d6a72e911ee9690cfcb9422385f987e9c18ce0e470ba38375c1bce32312ec65108eb7863b06bc11c37f41be60b5306a98252c10260e4b04fe87c0c12f60d2306959ef0aef870df30bf98384c710e0b52bde1c221c2ee55bc384038381c18560b2b06bd87bf410fa0c7d11de5770e100208c906f9821f47d0e0b0b11de879a42d0e0c2b0695822ac125621bcb0e1c200411920a910434836043d421f88bb61c2c8c1a46165cb361c30041992094106a0825c41ae20b710b5487aa43c9e174f0bc087f74a6860a9906a48289c1c4e0b2707238351c198e0a5704d38339cce86464306879bd0e17fa5de93ba1c24cc1666728cb3a1c7ad4d5b21ff71ce0824541a1e73438b9987992a6870a9906a48289c1c4e0b2707238351c198e0a5706739850c3d6a6ad90ffb824541a1e09d537815850e17fa46430687827542cca0c65041c8210c12665738a321c7ad4182a7842ad21c7be4142a09a104dc5c90e190e455ca921c7ad41be60c87154d834d416156c43862498fb42ed608eb063e821f4b4b97843abc685c3ab0870dfd06f99d20c2d7a0b5306a98304c1b5a0ab12f1e831aa9f0708c906c893c34125167838464837cc3cd20dad39415ae0e1be617f32dae5ce0e3d820d80a9c1c5f0ce101638386bd8b8f287070e4704735f60e100208c91f4e9860c50da0c870b438261c18560d2b0f95831ac12560deb124e5860e100208c904038241c18561f2b041582bac4339668384008201ce9060c2b0f7087d8476e9728384a5836f2a5071ee112c158a0e1bfa0df30f8192fb42ef60acb14035d20e100208c904038241c18561f2b041582bac3cd67e7ca841c5c141b09608384f987bcc1b462526af81c5ccc15396f038b99859929e07796906325dc0e1a9a0a311ca059c0e628217b0a381c2e54164a335d050e97fc419fd7303860082ff42f32085905fb830bc125e0b2f0557826bc2d060a9920818aab411f6083d06959d9f43dd6216ca081c37f41be67c0310b68d81c15d61eeb06f5830ac1a561f2b0403823ec130e0b533101c304c1c26) (ReplayFast.packedGroup 6 0x40eab18dd946caa36751abe8dc332417e608b5065a98b92ea37173325f55546e2e660ab6b28ddb06c3eee0ab70f9b85fc413aa611b2e289a142c2370bb30fd99986c1c8e0a270473859943dca0b48b30dc2ff417e60a5706eb917cc10863e41062582b5c1072171304c68851ad83773eb05f9821cc97d617f1238587c2c103e09d537f59ebe42e4e404b072387b9411ce1664b7f5c2df43e92526b07138391c1a8e0c9704cb85e5cbee54beb862f971aae7d75deb062f9dbcca8d543eb866b82fd415e55deb86008332417fa0bf323858378c2fc6081f3b7985fc413aa60eb07238291c2e4e40eb0bd48389c164e08b506448351c198e459306738275c127209650579829643fb20bf50f7c85d04f4d60d1b0b8d83184113e0c2b06959364c5536097b0bde8f9f2c1d70a270fa4503ae199217271f2e85ea2ded70c01066482ff417e6173d045e82ddc149e16af05df87bfc2ffe085f0faf87fbc2e6609d50bf8832743d2e099706cb8391c1a8e0cc7052387b9c14ae0ad70b738259410721fd9042185d043f66168904bc9b22af4d70c01052385d9c2e820a790b62549ae144e08e706a487b942cc95c6baa359ebe4114e7a5d255e551aea17a282d2c35511ae16be786ba3d985a7ab0d72d1f3dce5a1ae18020bfd0b8682e7c2fe20a9ca035c23243d6a0df317ae95974db5616fd04b4826f43d7a462b2bc98354c2d960c9304ba9f33413b6655d251e5b6ae2efa087d040087ad41bfa0df32bc985b54c07a08232c1e830ac10560aab0bd582bac18b6095b056d8321c413a1e9d0fde826741b3a792b06a982d4c112617230b4987f8c1c260e4b04fc82c6c2e360e2b069585fac3cb60ddb20e6820d42e6a0d65067287c94ec7a17a506b4829641ab20c9106c087c843f420b51319582e3cea55632b86008332414820891045b911743e6d752b85979b1741afe0cbf2c155e4ae180e0a070703838ac1a560b2b0bf585c6c17b60df904fc87ad41be60b0b0b6a9d3728c5708c90bbe825a4137a1ebd21295c8ae1bfa0df3068d960f41bf21f43221585fcc2d960acb2d969537288570df338ee82c2ab057080106fe837cc10560aab062d8256c2ef6347d3b6585bf415960b0b38ee87a74133a0d9d06a58384c1c9641cd041185c8c2d2608350b9a827e41aca0ce5058d87c941c56763d0f2d835a42f4a0c9104e0829641b021f210fd082d44b0b976cb846487ad4b4260df2a365c20041bfa16990f4c8266417320e3706fb820bc1c5e08af065787abc175e0d01060187be41a360b1b0b8d830ac1c560d2b05758321c1ad61e5b063d82fec160e0ddb04bd8281c1aa60b530b6e823243d6a0b8905ca9f92c12520af13725837cca29616fd04a5836f416161fd319c085b2c1b4a560ca8a5c23246fba0be920e65f92e3d6a664b3725c2454142a09cf238582f3acc970df32e259c92c16160b13043e9c24ae4971eb506f985fcc137a16d53d4e5712e3d6a0df304898335455ba0b0ab225c20041bfa6f8b0f4c826643f9e08af0f7c901cce915404b8b938391c144e0b48b7c5d6fcc172a7e8b061e9ee2c177e7d8abdc5c300497160b413ec552e2ec7164e8b06ef9f62ac7170bfd0fc19f62e3d6a758b071e830fcf415758b8f5a9e62c167e0dff3d055e62e3d6a718b061782abcf415718b8f5a99a2c2f2a0a3f3d055fa2e191e0c4f33619f82a9d17668b0f6f836fc8c15668b8f5a9f22c1aee16ff1c108bd74122a0a150fcf91c2c2ebd7c8b8f5a9822cf4156c8b857987dd43fc9748b86f98346c2e360c2b0695825ec140e09fd0f7e9304c16a5608b8f5a837cc1b6e0e3f04058282c9a16570b848a91ecc3d3d470bae859038c7c820a570f2b8391c2e8e0a2704539ebe4a0655d0b84638bf34e8c54d0b86fe928243db60ddb05ed830ac1a560b2b0bbd95b342e360e07381e87c0afc172f5d04fe87bf41be66b832bc992ccc6fb9460b8f5a9e82e1be6420b058a8bd7413fa1efd35c196cca84171eb506fe9108c1aa60b532bf9859ec12f62f5d0615834ac142a0dbb0bdd85dec190e171b3e39925cc1c3a1f03063e9db0aafe70df304fe87bf412963e86adf9c23243d6a0ac90f64827243f527733040a82c54122a0a15336187f7480e669f2a2f9c295c1bae3e4117985a7cec3e6442305a99e1cc1afd61f3a3799108c16a678730bbf5bbce1c4e4ef386a38265aede717f53d7c8941c15e546f3866482fcc16fa65b32bb9859543caa095506ef8322c12be6cf384cf85ccc2fe21665047382b9c2dce0e470ba38331c3dce0c970fcb8365c9ee65f73848e82ef419394f738439826242fc95773aa398300417fa5d73048685c34173e17330bf882a7486e70a993eb9c9374132d5d73bab99b5ce156e17f12ed95d5ce8f66442306a982d4c92e609fd0f5e85e7a92e7080106fe859ec3cf6311d0615838ac16d60dbb0bdd85dec190e0a1b070e9f1cc3e062fc1069182c8c14021f0906ae5f1ce1bfa0df30bfe8204c9b660b0aaa39d108c16a60b7f3c39c37cc3d7a77c30609827f4f5666073b86e859ea80e70d1b0b8d830ac1a560c8704bd8281ccf67509306a951ece2fe240e31f208295c3cae0e470ba38289c114e7af90fa4576ce153253332d0c536ce1be64423362992acacb670c01066482ff42f320c59049b828bc2f9e0dcf0b9985fc43cca08e706739dace1c8e0d470b938389c82657ab3a0598324c88460d52a559c20041bfa4423043e8354c16a61efd04c987d0c2cf6097b0615834ac1c360dbb0b8d838743df2584d06d0826e281670dfd314187c0c1aa630590bbd5dcce1be62f5d04fe87bf4137a5b33b92195e4c96670c2b05658fa82a66736111f2058cce3d6a083504da9f7b41aa65d1d05a95d4ce7c820a570f2b8391c2e8e0a2704539ebe42e921f492b9e9ee7282677af90bd4832241a916e33846485dac2cf62e5cab19da134957a7af8a319d20ccd0657a3385138834417fa0a27069382c9cbbd20e470fa38331c1bae0a6704eb8c8c41c0a0a0529c187bcab0670a1d1eae5a0ce187a50bca419c30f4d6c5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9330625832d43fea1fa505f253a9e18020bfd0b938229c1c8e17470fd382d1c3cae4053070254a9e1bfa177b19988a8443e055ca785fe83814140a265d05ec821e445a144a7ac7182322f14f1f792c53c23243d6a0df3322583374a64e0e290bca836dc191e1fcf061787b7c187e0e3f059f8202c14164d0b040a95c2aa64f1eb523659449c1c7a0d77062782abc147e0dbf0b7f837fc70422f5d05ca824548f661f9ea893c332417e64adb201385cf4117a66270b4a9189c10bd6627a46d9189e11921eb5048a9176c5eba59db04949661c100208c9204385bf417d21e7d389d95e4c1bf209f9301e907341ab20cb90695824ac1b0140278f5a9bf6cdb0e0815048a82854928e54d92ca390f1ca4ba08df056f85c3c2d6e0b5f23d950f1e180275c7072087ddc2dee6d72bae3c300419927ec706a0825c41ae21e4f0ba782a641a920a27181695e32fd8f0c0105fe9b51ce68e4ac7048685c342fe217332d63c7d24dde60a9ca563c5a7417fa0bf30bf885ccc3e920a27071382c9c1c8e0d4706638291c3e2e0c9706738265c13ae5f470f698374c705a0af2afa3c300417fa0bf323d992e1c123a0de305f182874153a0d8d160e5cd1e15ea7af90b938391c144e08e73aa35b51e173e165f29c35d51e2fe2173305a4859943dca76f2aca3c3324ec8e0bf2a4a3c232419920bf32bc387c144cda092906749a91cec8f165504aa8267c153217f10b999156ad48f0a77060083324808e0d4104b8835c416e21e4f0ba785e042e1e0d0f054c835241c4e578d06a38269c19ce39c139a15011e15327f87865f85dfc16fe703aa7c3c37f4487a0df2abc3c5f7c8b360a77065f85dfc16fe7386a5c3c33fce70f47b329c3d2fac2d3d638785fe82fcc13c617e317165b61e11922f5d305d9676c12520ce93e43978eab30f1eb506fe837ccbfe27e87266685fccb5757e878400837f42ffa583d0615820ac1a7608ad258387ad42efa5e072bc982cd4ca0e0c9306a95f21e18020bfd3d03824341a1a0cbf2ff885afcd6760b25050e82c7c15320d313381830b2810f1eb506fe85df4bc0e57931d2382cd41aa60b53389d953743e860df8a583c5bf46fba514b0709834ace1fa171b06fc827e413820cb906c05941e1bfa08070503918b418560d2b064987e1c2e3609cb0451827e2bc0f1eb506f985fcc12960b4b31998b8c416a57a0786008332417e60b252e5d9f7ec3caa0d5505db82a3c127e1f3f29fd829b4143a6b3b048f834c48ff617670fb38391c1a8e0dc7060b8251c2cae0db10f2885d041a9a6e5ca3fdc2714ef260893049c8354c675a09f8a9fdd8e14107d63fb854c82e54c6197dfbabdd937ec143a75faa6fdd17ecebf77cbb215d906ecec7545fb85fe82fcc14da6b3b054c9b5ec1c9a56fb06f182f8c113e0d310f768e6f43e2d56fb85fe82fccf6f6577b0b698374c1506170b054f834c485f70cc905299a6ec2f6217a905e385f1c12a217d506a385d1c134e0ce705ab8385c3e260c2d325d836341c721e950ff885992aef7487b04a89cdec3f617b7b8ba78383c1a6217b139bdc371c2f8e0e470ba38295c1c2e6e5cb6bdc30041992547b2cbd825c42e9e0b9525ad565ee19920bf305be9a6ec2f5209510fd88371c2f8e0e470ba38291c162e1f17042b8295c124e0e170656931ec15160a9f04be834c4172a2edd0b76531ee7c825ad30496551ee19921e4f063e85bf4157a69bb1807521eeeda669d30496541ee2da61ed30579501ee17fa0bf306f185f8c67794fbb86008ec04199157bb8600833242e221f110fbb85bdcb3760a1d054c82ec41b8e17c704138391c2e8e0cc7052b8375c2dae3e41245e566eec70a1676b4ddc5c9cfd760e470f288371c3f6141bbb1c282bfafd770c010b938229c1c8e174706e382d1c2f620a310ba056aee166a1e7d2e1687c0cb65a3dad0bbd50aeec70a0cfebe5ddf9e42f1d5cbb85c785dfc16fe0a770bef9d8eac9770cc906e382f1c1c8e0d470b9382d9c7ea217a8b05dc37ccef36209d06fc830ac12b208072c1e8354c16a633810489930ead6771eb5049a954ecaf265c2d04c98354c100e462d061585ce4a485553b86f985fcc839a4ccd069585ce42e3609f8b89dc346c2e360c2b06959452c8e795e3bbd1d8287c13de663abb1dc2a64172a703ab31dc2e541532543abd1dc37ccef36209d06fc830ac12b208072c1e8354c6702603d261dd2fb42d967cccaa1dc37bc103e59db110087cdc181e0ce9381dc3324a17a3e4129998795c13e256d8b7edc300417fa1799062c824dc17ee0a2f0fd79776c102a7ddb05679176c2d2a0dcebeedc7c14e6055ddb8f5a93b6c1b9e091522ed9976ee6060acea2edc5964ef360df8acedc2bac1bd60c2b0f958201c130e0d53391582d4abdb70b2504a8836129db717f10b9991b6ccdb745690f3251b6e15ea7af9063290e0c2e4d4adb846487ad415921fa92035820541b6a0915050a8332417e6439b16ae9fd6c2e7a08bd246dc217c2e6617f1054c9f5cc19397f5bb7ad82fdccb656f5b860083324e6b60d4104b885aa43c9e174f054c92d6ea6664f22b9adde56c133e1733066482fccf2b6165504aa8267c2fe20a9922add15a42cc9795b866482ff417e64a5b0b6987b4c1ba616f70b2f82b7cede617f130758391c2e4e1ee70bd4822d4191217e4a52dc300417fa4b9b262d82434173e686b0bf890dca98b7545b0fbb9b5caa8b7445b046f9e1aa88b74f9b05bf8ce041a261ebd04288201ce1fa16fd061587ef4df370d3b045653e6e8e164beabbcdc346c2e360c2b069585dec190e0a07143652e6eaa361733292e82e7cea35439bb7b59166ccb66569b04af82b7c11be16b722355166e18020cc904b8835c416e20d0f0607827542e66166506738351c1c4e0a9906a455a6e19920bf305be996ccf93616550f2a825541bbe1f3f06459b3caf9370c01066482ff4e136090d063b82e7c2e6617f1343587a5ced660996b84dc2ff417e6631b0b6987b4c1ba616f70b2f8287cede609d50bf885994c1d60ce707238351c1c4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x724f0615859ec100e1efd1bb6837a43cfa0b0b25f682a1c12460e2b05cd82312e49f0dfd06f985dec190e1f871bee87c0c16161efd2f918b572c89f1eb5049a834d46e5623bd06158d91ae09f093504945413ef71e0b0ab027c59ec12f60d7b0615834ac1656082b0475859ac4bba7fb6bdc7c7ad42f8a099306a952e3e1ace0b6707238351c148e0a5704339354adb1f1eb50fe29048aeb1f09fd260187bf2cb1f1eb525db8205414ea0db50fda82c543e2a0d15070a9603c13fa1efd2b4785e8cf01d568fad479704c10fa372b05bf56a3ea51e5c13043e8dcac2edd528fae479704c10fa372b05975723ea91e5c13043e8dcac14ed548fac479923eb826087d1b9585f7ab11f1725060082ff43e9a540f3587824341a1a0bbf22118a6f412a616bf2bf9828743f5276d305165ac3e861e0adf0b2f9be4c3fba6a52a187d743c137e6d0eae87dd0dcda1f08c906fe837cc884665232e09821f41aa6095306158dcac12960a432bf985dac3fb616fb05b1829a4151a0903041187e241c125dc3052c87f74445a1fa705338391c3e8e0a5706eb87b5ce925540fae09821f46e560b8ebc07d6f0c1aa5580f86fe859ec3cf6097b06bd830ac1c560d2b059582bac11360d9b069d82aec1b7617bb0bbd8321c3f0e17eb071d827ec1c0e0d5304a985e8c148645f707019a59c16c545f78400837f4b1ee169904cc836641c6e0df70417838bc195e1eaf05d787d3c179e09cf05a285b3c3e6a0db9071282fccb94e4ea70fd38319c67da0e470ba387b9c1bae0de71918900cce34d58f78600837f417fa1f0305118388c124647b722bb939dc2f32093705fb828bc2d5e08cf0f97888b42e4a0a1d0fd38319c1c8e17470b9385f1c67da34e90bd88a0743d9d457785fe82fcc1bc617e3067788b7411be0b7f06898384c5b865243044f539de11920df30b4e99edc161627ab04a58244c120a52a7303b824a41c3a0d5d0bc4835a419220b8f3fb19e1dc3fba60a8bc3bc5dbc2e4a17df283b835fcf92d50778fee93a4ac0ef0a09063e82d72ff6f080104649d04cd8260ab12c09824a2cf6f087d2f9151ede3f7a176d2f918c01c3e594bb7bdd396c5cacae5db70b4c824bcadad5db78f5a994dc2f460d530f2982f142f8a0825061282ed4a36e1ee330ab546deb96e7eb714de9895afd6f080d043b8263c13be09bf0bdf831fc1ade0d1f1030822fc14ae1e573e308391c2e8e4c57055f572de10020dfd0b3d825ec18560d2b0bd5834ec1576177b0fc3823ac18925cd7319b82034141a0e0d043b8263c13be09bf0bdf831fc1ade0d1f04768818484ae0abeb19bc2004c4ae52d70f96823b419da0ba10b3e9a65aca6f0a73349b820bc13be56d6b49bc20041bfa6ed70fbc85c94c86e080d0606838342e06087704c7826fc2f7e0c7f05808220410060e0306ca9d0dc12f60d2b04fd82d8cb6ae1e52ba1bddf5c537a0abeb21bc37f4adae0e3706fb838bc195e1eaf05d78300c12065d532beb8a6f42e5e77d7b92b9ef4aafaf0cc90f5a859ec12f60c2b069582bac11d609fb062482d8c1aa61e530be287f142d9e0ccf16cf8f69cc9b233ed1a74834bc2e5e74973c7387d2c3f522b5121115bb5ec2ae40d706b795b5ec4ae29bd04bd834ac11d60c49050483824d32d52d786fe8304ce92e39070f815735e10021ea125b35335e10020dfd06a98254c148635ff06898384c548609230f509490c96cd40d7840087ad41bfa0825364b8254c181a0e0d058082204b6af08c9362182824d2ae167b0f3d825ec18560e2b06958d004117608eb0524829a410d217ad045f5a55eca4657f3061585dac4f796157840087ad41bfa1e9904cc87d3c104a0af8ab2bc346c2e361f1b0615834ac16560aeb20335c95e1b2a172537e95895ed92e6456a12bc295c3cae0e470ba39315e1b8e08a719f68d3a2c8af1eb50b4e9c38cd8860a0907049a65c13fa1efd3291821f41856372b0bb589ef4afe61e5304a985e8c178a17c50bef835fc171e0a770597832fc2ede0bfd05f99da5c1bc617e336a98237c5b86089eb4cbc20041192167b04bd830ac1a56082b0575823ac443a0d80bb4bc27f43dfa6523043e830ac6e56176b13de95fcc3ca617a30bbf9f25e3cfe0d953de95b25eae2e449724515d25e1be67c610709981ca892f1eb5041295c5c5eba177b047d830ac1a56176b0f759129abe2f0a470be385d042ca21fb0ab8bc7ad43ef2082515569629ab62f0801230b82bac3dd60c2b069585dac3fb60a3b0b3d9b8cc12560a4906249a59c13fa1efd3f0b9bf8c179a0dcd0be082e841b017e178400837f41a020c03340b82734780e1e8ca30bc20041bfa486734b39b59c2d320e3706fb820bc1c5e0caf0f5782ebc1a020c0332f39605ceb4d7817b666859eab02f4817340bc3174d88548178464837cc139a63e72253829242cf61e7b0434829a418560e2b0643820ec3d1a087d0fde82c2c1c2628acb1f3c7dac11d60e2b0695820ec12f609fd0f5e87a32cbcf1efd31f6859ec3cf6097b0615838ac1a560d3b06dd85eec190e1f87041d822ec11d60a492bb385e8c1ac61f4f2ea99a39c2e4a78e704788273c1c3a1733387185974179e1f3338c99729af1cf08c90504824a2d1cf08c9046687e34115a0a5d042e9af4c12520869053485eb41a5d57678f5a82f341b9a0d530f2982ed4a6cd4b67846482ba41ba1536786f98297413960b0b070987a32dacf0dfd30b39bf8c3dfa0bcd06e68794c2e866266b4b3c20041bfa0c0d050682732c2cf1eb506fe837ccdfc60bcd06e68354c3ca61fc50ba19899c13fa44a704d68252c8eba1f6ab133c20042cf61e7b04bd830ac1c560d2b0415820ec11d60a4939e985f043d194867871d824ec1a560b2b2033c25ec19d65da6afd3c2004118216c10fd65de9eaaba67a6abd3c7f74f67167a7840e8358cf14d7ba784038281c1c0e0c2b069582cac15d608eb06bd9769e894e1efcb6d3c391c14ae6ad8bad3ce4b4119155a7846082942cb4f08a506d25169e119216bd0f5e92fb43cfa0928b8d3c2fcce326) (ReplayFast.packedGroup 6 0x677f05ca9f93416fe54d9067f59dfe2efe54d9057f5edfe2fbe54d9041f5adfe18020a470b6382c5c3e2e17410656820043e420a31120e905fc1ac208930560824e41aa633ad0b7c5c5fe143a0cbf2a6c85afa82ff080106c08d9443fc16e7f85e985e929cff54d9323f5d9fe3e9217f106e79b1fc119e17250bfc5a9fe13e24c7f06e79b1fc119e09950b928f2043e916c7fbddf9e29a98ff169506ea93c0c3e91647fb1ef8300417fa55bf0bcc82164126e0bf7051787ebc2d0608cf0f9782a64f14e7bbf06e785a54b4317bbf840087ad4122a75bf3bcd8c2f41a2616593206836042d8208c1385f5d6fee8060aceaadfc300419926abf072085c443e2209a90b7b859dc15320a1d04d88371c2f8e0827072385d1c198e0a5706eb85b5c91796abf860082ff4e47e40bf0fc185d3c15fe0a99050e82e54d4a677af066b824b41a5a0e4706a68363495b170bf85a9925f446360806a05fc300419920bfd054c93c8ca17a090d068685c342d7e0e2d050e8305c142e091707238351c3e8e172704cb8349c927e1ef5059287d241bde09f11737904fa927f0cc91c609db4c16d22d2ca09fc23244cda33810689824a4100e1ebd0428830acdf3670fcad1fc3004143a62aea51fc28749e5d723f860083324151e0ddf0f9f87ca4107e0a99050e93cbc182e0a17070b8245c1c8e0d470ba387d1c148e09c70be38349cd7be1ef5059287d2417e2174106a8828c413616bdf86009dc0c2e820b9518e058f7e180251df05db82a3c145e0ddf0f9f820fc132a1725054c82874d3bf770318e08d8f49e5d51df860082ff4d9be1799049b82fdc3e5e09950b9282a64143a7adf911687e9c18ce0a67072385d1c3e8e17270be38349c40816cdf860083324a1be0e410f8885bdc2cee1725054c82874ab3e17b0a86fdb57c18020bfd0b9290d7c121a0d0d06c785afc1c5a0995054c82874122e76d31c6087d1c1a4e3fbca1afc2654153274bd34265b57e17fa1f830ba782bfccabf172525975157e3dba5a5ebcafc295c2cce695f860082ff4140a455307025857e1056092b0b95830ac1a561f2b040385a1c19f6465f85a99b1bc1aa55a5fb92f911bcef86758eb92fc2dfcc0be1f793a2f85c9414ee0b2f065f9517ae8bf485f06645517e1afe17df06ca87b8c2efe1fdd3f975217e2d521ea92ce998e7ac0bf176f0f5a90cbc162a54af0615834ac3db6167b040385a1c13fa0d533697914f2e73f167b2d3a9813ac73f1fdd3c5750e7e18020a470bb385d0417720dc4bacfd067c1191559f86e385f1c104e0e470ba38331c14ae0dd70b6b9ab649179419fb18f94a7c15921e6904de91c7cc13e08b111ee85cac8c5e1f2b2cf7833ec4d4d529f8464837ccb05e17f304a582d4c180e0e0704838e11c1c560b2b0f9582eac1af61e6b381999dbac13f0c6b0b35879ac18560b2b0f958321c1af6090733d951c7e2f561fab0615838ac2cf60807054399ecac63f0dfd06f9827f4760e167b0f3d825ec1af60b7b33d782d4c1aa60c2b0715834ac16561f2b041585eac15d60e1b062d8256c15b6177b0bfd8321c17560d6b0bf58286c3cb60cdb0b8d87d6c110e166b0bed93e1ca2de701f3c1193d7416160b43046585dcae03f0801046487ad41bfa0df3397793d74161617fd0fa182d0c159608cb0b659a88ca3de0ac92cf7859a41522097506c09a5bc112a796f0f9285b9413420aa10658567be100208b1055882284106151ef846487ad41252676f2f1185d442d727aef04ba82b94cb4e1ed4bd77c7ad43f6a456f38b782e92e5df0801046487ad41bfa0df30bf98204c1c960d4b05c985c8c1a46562323b7824a4cede175104f482ba41b02097522b783054114a0ba505609688acedf4a6f040051dbe100208c90f5a82b241ad20a9106c083364f2de756f04ba85e945d7a1734bab7c7ad41b6a696f22b7c7c94ac11796f8400832849425696f8f5a9f78ce2df0c150452545be100208c927378360415e2086918de539be10020a010f60949bc1161466f84038381c18560b2b31c1529be116255a70658549be10020d810be8833043d820ab0b637c37f4c4060df2ba37c289cdb4e7a32b237d3ebc16a5446f86fe837cc2cf60d7b061582cac2ef60c87070382d4cc4060d52b7d7c31f42fd14fafa7c38354aef5f09171f1e95abacf5f167b06bd830ac1656177b06438381c68f953af850c885b415d61eeb06f5830ac1a561f2b0403823ec130e49af0bd18d1f4fd5d49afb357906bc15de0cef285e506be555a7eaf943682dfc2efe0bef31fd879faad5f63230fa459abe68fa2aad2d915eabe14ee177f05c7832fca55d72afa9f68aab2a55f0a99285e58abe9e5e7703060b8385ceda60e470ba397c5aa95f092b047d974ba895f0ad52a915e2be2e4a0a77059782e3ca15d70af86998af9aa15f177f06ca832fcfe5f50bd19f68b0c4fba54f2f860082ff41a5a092d06c682634129a0d4d196852cbe132a732f854c960caa65f0e071a968f51a865f082b0bbd974be555a662eb697c7ad4162a6c9735c18b0f47aca2aacbc97c37f41be6167b06bd830ac1656177b06439490c1c0e0b0b04918264cf8261f02b317cb0f4b14d462f86f9820ac12560c2b06958201c2d0e504eb117c7b74b79e602f1f43837cc3dfa167b2211830ac12a60c87198d560bef79e0dbd0f7e831ec1c561e7ab017c23241bfa09690f349108cfa46098504a98ddb41a86336cbde7d39746fb95bcf846487ad41be60a1306898cdb4cb1e58cf06da824d4186a0d3511de82c2c97da384706158261c6eda165b0b3d87cac18c61efd06f5824a42d3a29bd053b835fce59e0b7f25679923cf99d4acf8ba798b3ae59f0a9506ca859bac59f648f0bbf9b33af99f0b7f2a079b33e165e5f130fee85dbc2e4a57a72b69879fab19f0dfd34a793d3c3dfa48a30b3d8b5743e060c2b312991d3a9e9f674f06a9821f4708d674f843e91d3e10020dfd06f982c2c97da0a870f438388c12460e2b059587eac173616bb042385cec118a47b7045082f42d29f08c906fe837cc1592)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd32105b385f54bdb5aba18600833242e221f11044887ddc3e6e08b70f588371c178e0e4706a385d9c14ae0b6710308b67c16ea08f5056282fe41b0995a18f71838b3cb4308090f99824e415c985a185589610c9f05b9a18664bc68560820d29059487ca411529ea0f8d0c21c413ee088f0f478213c2c9e0d4f3a3660686199208370b94ac103bd431faf32ed67a861132c540f750d7e9cb671aea1a25787ad39d43080105a287d1413421eb8eb50c27f48b4e1efcf350c85b415d61eeb06f5830ac1a561f2b0403823ec130edb20e550c38ac108d8aa18feeb5503e5431eb506f9859658442fd410682838d4db1e0b0afe50c300417fa17990fcc8216418b209f70617824bc155e09af0bd787ebc2d061fdd6a90612863d6ac0a1040a82454142a0dcf0be7ad4854642c32107238289c19ae174938d1bac8381430cc90b98bcc851e42ef210694b8c83de43aa217110bff0560818f2190b682bac3dd60deb0615834ac3e560807047d8261c165edb218ff6bdf046c0deb21866482fcd9e820c8931727cc863d6a0d19411074c86199217271d1878c87ff82c540d190c35d5ba41c321866485c9c3dce8d810bd477486199208b53e8d85ea41266172721c1829936a431ef1263f754863d6a173173108286418ea167510b682bac3dd609eb05ca830ac1a560b2b068d87a6c2cb6092b052d85a6d5442da217f10c20042cb216f93206837e41b020cc10460a0d04190a08a5069c83413cc431eb5411082a64172aea21048ab68861b9e173349107a8871442aa218567bff04e6058a21f11082cbc3fda88415820648862fe266daf110c2074617a77a6e110ff0843d698221ffe09157bf8430c35069c8d6b3b8430a1d7610670863dbab5c0f610c7ad415320b952d0c8373d004208cf04128aab4122a177b047d830ac1a561e9b0f6d8201c15360b2f0f5a9d9f4159e0d130baa8254cd5d2316d04ba600862e4a7adeffe0c7fb4165dbfc18bbd823ec18560d2b0b3d87bac2d0e96c0fbe0db1bc16a5b7c1860082ff57682080d048683434161a170d0fdb87a3c1c5e1edf06df829fc1306d4c142e087b7547821fed3d5768f073b825a5f05e2820b541820c993b6967706105a0c17072385c9c67da90c15ae0c7ad4555a0b15364b833ec5aca2c3cc2e0c7ad415320b955860b1b05a182177b06158596c105aa0c1048b9686417ea1725059287d1c173e0b6f06f78349c3dae09150b2c85d543e9209f30bb89b9fb2d8308c906f994f8c9145c6c18f5abb3042e4aeac1058f85f151981eac1869885ec41b8e17c7072385d1c3e2e08d706eb8319c2dae1eed19189ccc43f260c730f797b3063d6a0b6f0412a330619921f4d52a0b8203a9831eb5050c879d442da0aeb0f75837ac18560d2b0f958201c11f609876860bfd0561831fed065f74306555a90c185b785c9541830c2d050b93bcc927dff419b0382d4cd8de0cbecfa0c371c41a2f740d7a0d704c640dcf418be582ecc3de5f74185fe8371c2f8e0827072385d1c198e0dd70b6b9063376834a3f060b8245c1c8e1f470b938375c3dae33ed1918968fc3dea09f307199c2bb068316590b527f5069fb21eb4dea0c5bf42d7a0b0acea0c33243e9af5416aa0822a5eb01f541866487ca5eb01d541866482a65a302a5418694b150748820b953fc39536413e21f4905138389c124e0d2705938391c1a8e17470fa38331c192e0a5705638269c132e17c7048b8275de882ba41532099cf419920bfd6e2082fcb4c830bfd05f982fd4a0f6673cdd20c2ff417e60d8306f182f8c19060cff050eaf8042ca20d8d0fd885c84185a212d072682474be05dc418b698274ccefe0c9d050e87da43f61f441860082ff4121a0d0d38bf830b348830c0105fe85e643f320859062c826bc3f5e16830597a2106a9b26a7f373e6c10618020cc905febd6042f321f99042c824dc17ee0a2f0b57826bc3f5e1f810b4182a64165e54d9373e8287527021f05209f833a42f521727072387b1c1b8e0a270fd3835443f621ef53b3f64e06159eed81273fbf6043dc608cefec0c7ad4d8fe7303050a996cbdb03081504ca9cc0c119d8d81864483793eb030c010664b46041c8217110f88836a43eee16f7054c829dca9b21677050e826c41b8e0e47052bb5a03a3030c010664a5a041a82097106b887aa43c9e174f054c82524144e0e47052b82e3ca9b2d6819f20991fb2d03908105df87bfc2ffe0a9906bf9536411fe0a1d05ca820043d6af8810b9282c94124a08ef0ff787c7cf14e30bd19c08344c827e093504038301c18560e2b0ff5834ec117608ad2fd38360411420ca137d77e2061802d0811f2094ccc14ae095705f88391c198e264124d174206d3be0c00c840c5a75c1030c01066482ff5a602090d06868377c1082717f054c830b4182e0a17070b8245c1c8e0d470ba387d1c2e4e09c70be38349c2f520b95066485d243e922f810ff4a0403a6030a99207faf40416fe17df0bbf82e54fc99bd0186008332417fa0bf32a6c923fd74020d8306f182f8c3f161f0b05cabb8057c020e470f638371c144e1749508085d049f7609470498820641a8e089704f668406146226414080c26c4164a0d50df00c3004148e1f17160e7b80616fa0bf106c687d24144e0e2707238351c192e09970bcb82474177a089cdd00c300417fa0bf3600085b4c3da609d306e982e2c1506170b273f82e543dc60aef3c53ad0059802174105f883634b58dcc0185238f1041c8e43eada00c200418021eb50f9082e041a9a0a3120bf823042d8270bf06898287c164a42ad132090bec15be0e47044482854d6fdc00186008332417e60b7d38ff832a43d16723f05ca94ccc7c820bf1052b8595c3cae095707238351c2e8e0cc705138225c18ae17170463825f4195a2edd0ba0828c42dd971ff85ca939fc18026aff05c083534146263fb1f209cdec14ae09b1072387b1c1aa16aff860083324a6663e41052b8795c12ae0e470ba38331c1b8e08a7046385ea42e8209310610826c291ff7b7f33bf82e5419fe7e4ca07fc2874f6fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb957418859541aaa093f0645825bc13de091f051e87b8c153264d9107392e3dacc21f490fd38219c18620e4706a38d5fc148e0b57044185d043e2632ecf418fc0c52062cb510f71833bbe0631eff36c9a094411dd9031860082ff4172abcd17ae8824341a1a1fbf04c182dbc147a0b1f3054838b415320cbf0b4e83594182e0e17048b8345c1c8e17470fa38331c11ae0dd70be38349c3dae166719188d3a42e920a050f7985afc101209390f99831cc3f7a0ae50fa5b1c43eba30c010664b674412e20d710f2787fdc15320a3d3a3783923b3a30c0105fe82fcd96a20de30bf187a0c19de081f044f8b70c147a732f220482a6411be2a5105bf833fc14b216d90f6c82814f8c20c5f049c82ee42cf61e7b0ba08e7b418560e2b05238202418b6095b0f2d8391c15ca0a27066b87ccc3e9216f30bb882f4d74c1bcd185fe82fcc3f061ed30ba782bbc147a3e1efa68c2e55a1a20aef051e87b8c2de676f34268c335c13ae0e4706638291c2e4e0b270fa485d241802444d0664743463ef21f4d47a88aab418c61e630bbd823ec18560d2b0b3d87badad42177ec7a8d912daea21fdd5cd075d477aa228bd3acf79d462d320e3706fb820bc1c5e0caf0f5782ebd96a1eb518539aad463e9ad250e5a8c2e555aa18b518bbd823ec18560d2b0f4d87b6c15361687795060d462cf6d55122376f547ae22bf111556675477f822aacf6a8e70848abdad51851e83324ea665632faa8c7bace55e266ceaa8c8d44555995518f5a837cc1a161e770fc7822bc3d7e09ff0fb782095c2a23e410f2b85d1c114e0a3d3d7c9f933c2a3c1510ff6825fb82a3b2610f5a8e0842cf61e7b04bd830ac1c560d2b04158226c18b6177b04cd8796c2e362aad051e9038c3f3e0915792885fbcc7f6097f119687dfbe4a31eb50baabf883a4a31f7906ca87b8d04a2a860e128c344c88198251866482fcc1c7a1f3d065e825dc109e0caf061f826fc17fe08a90feebe143c8a31eb54108837cb88a31eb50612a2e43f0a31eb505c4ad245f7220bc50be287f143e3e1fef6b30a7984c9b20a990fa487e9c14ce0e470fa38291c3dae0c0105feadf8417e28161279c85d0413e616f3061887dd42d46439efdc8f6e4577231fed06bf76e474b220d7f0b9282a65aa228090c5c8ec8445c5e3efed9c8c300417fa0a53137f8e0ec10860a050b2b831841a8e08970fab9e74b5b230e2d04a6835356fc236d10bfaac5841c09e591e908a70434b230c014b40b1a4411fe0d7f60f0af184c2be1fef4df0834943e3eea61326c93cbc3f4e0a67072387d1c148e1f17052b87b5d2d2217cd06c689bfc2e8217930598837b32d2397a1305e85fd502c1c691aa6c835fb0d2308c90f6d8276c2fb682910615838ac3e560ac9069d822ec16f608ad0b7e82eb41c2637dcc148c23243db609db0615838ac15d60d3b045d824a4115aa710da48c7ad414320e19048c85ed418ea1e7510b682bac2dd60deb0b92830ac1c561f2b04038211c130e0d7f0ff6b9a85a4c28091847f82875a101bf118bbd823ec19f60c2b069587cac18d61eeb0b959daf3ae2358a730af88f73ce23b5c12d2f69c463d7a332ce388c37cc12b60d5b0615838ac2cf60a875ea06ac462db209d5063292cc41c09b31186648c5fc80f59311ba4b91033c6230b7f543068c4613fa1efd0f5eae583fa231ecd26f16f446cd06615f5e3082d4cc06685a15288831acd99a465eea88c37f4881a0a434f08694462ef608fb0615834ac18d61eeb0558836b49f05a91186e5837b392231fb9043c8e0ebe22308c929219913c18560c6b0458833446e5609292f91b2a842dd59e1186fe97fc4a9b21fbd0b3d835ec6bfe1653061582cac14460e2314d785eac15760dbb0bdd85dec190e0e07070e9335c2eb9b21197178a6bba4231eb506f99124c100e0c2b4108c321c3f0e0b0b069a99edb38231eb506f9a604418560e1b044d8366c190e1f87048282c2c1326087d069ab3a842d6609cacc08c20041be61eab063587cec100e689304a98fa1c132616fd05858e26cc89e372b0543bba84a51a0cd1071582044103632cedbf0c300417fafbe107028281413b223711b687ef863f4e26ff0723a058337c30801046487ad54bc20b5304038301c120e74830615838ac3e56089b06cd834ec11761e6b0482822b4bf4e0d810fa882a8411620d4506c89c13b4bc31eb506fe837cc18260e1319b68354c100e0c2b0bbd8321c3f0e52430f8182c2c11460d356bd070787a8c27d82c0f0c37f41be617f30b5e8384c710e09fd2249908142cf61e7b0615838ac1a76177b045d822b43e06094305d676b8755c20800cd70c20055e82aae18b3d879ec12f69f610615838ac1a560a010575830ec1a760dbb0bdd85dec190e1f870bf5822ec11d60e1d627085af41c267c09280a822b389c30801046487ad41bfa0df377d0a558416160a09049487af42f221f7106b487ed4136a0a492f9185b043e060a43063667d8610020df30b3d879ec1af6739f0615838ac1656082b06dd85eec2ef60c8705d5822ec170e0e0706c08387506c20b0b77d0838243cba584d0b508232ccb1d83618f5a837f42d7a0e13224987c0c12860e431643831b55d4216d50628655861bfa7e230f2e87c0c149a0a433c9c6e5861192092923378df741bd20b530615836b458f9b1618fd38299c1c8e1f47052b87b5cc179816185238295cd2be2c81176e67986182e0d1707238331c148e0a570b3391a13acc30a2706938391c3e8e0a47052b8299c8d09ba618f5a82e94e2de17a4f530c305c1a2e0e4706638291cf2bdb261850c94c8ba4c30df3234a8594c1c2637fb0585829f4be45bc61857587bac1bd60c2b069587cac100e08fb04c39197ba8c308012a6c8ce041a260b91385f8201c2d820c2b0bbd8f4f3d0c30d955430c7b8c8c65c861859b82a642e4a559f13007418618020bfd0bcc87e6410b2093705fb85abc159ea7a10f677be861be63e87043e87af41616781704fe75e8610fa09cacbd0d93648e520e2cd3d0c5fe58f431fa704338391c1a8e) (ReplayFast.packedGroup 6 0xa8f06ef87cfc3d160b9561c4833757c9217a359c487b8c12de58a7056eb1625ea823e4111ee8295c2cae082b049585cac617a0e4706a3830ac1a561f2b04f78359c3ece0c6b040385a1c19f60b5306a9991bc3fc60893048f828943f0a09c5064882d441161be49e2c485f7de712fbb1056eaae2413deeb8904b783495d4c2e78945249edfcc2bebc612a6cb162537c2091f56c88263518918a498f5ab162552e2c6b12797ab644131a1f0d0be6ad42412bef50904cf83055e892091f4624f3424c9b1f4498f5a837f4148a0c35642487af42efa16bd3c97b964414860dad1aff8248de221c8498f5aa1a45c0920975046a9e4bdcb21e04986feb16241c260a433c978d7fc2dfa0823722885ef47d0e0c2b59c8836443e760b2d0bd679e27ea8283897dc4829b51711fb89841f90814bfe29b8987099e4bbd713c5896ed86ae278b12c251391f62e278b12723ef9c4c7ad567130bc50be287f14104a838904b770e277662fbb0c1c4c332417e6c5890b2a83554145e0ddf04f7b94c4123df58985fe82fcc3da616f706ca87b8c7c3dc58985fe82fcc170617830bc587e2c2eee1f770b278793c3d5e0e3f0bdf85bfc3ffe321d066487ad5d9120bc50be287f14104a089f040f833bc1b2a1ee31993aaa243f4e086706338391c1a8e17470bb382d9c2f8edc88d544c3004199224ed050282ee46176174105238251c1c8e0d4706b387d9db913cc891190acc43d913f9090fa6a32239913095131c36322614e6f88922af85e8d49120d956244692263dbadfb0e244c7de43dbab270fc44c2e54147a173105bf82a65154217a34b8487de42e4a655f1d98833fc840a0a0529508594c1272167b06bd89eac18560b2b0bbd8321c3f0e0e07783865c2619de835115568798c8e065ff10bbd823ec103e0cff0615834ac1a2658330fed87cec100e0b3b04a982494115a089f5e84ccdb42d7a0bad3e0485a335a13746f2010734263f4ed6b116737d4262fe2ab10da84f2444140a1fa7137f8391c3f661ee705f27e4263d6a0a19070c824642f6a0c755084821dc131e09df04df85efc18fecb50d084f7fc43ef28e0963048223c42da1eeb0695823ec555ae3f0c704c213c42da1eeb0695823ec555ae6a106bf71827e41216f706a785d3c42da1eeb0695823ec555ae6a160047c82618020cc94004885b415d61eeb06f5bd54418560d2b0f958201c11f6098715568d1f5cd42360705a9991bc11261fe3500485c443e220891045b859dc3e6e0a251a748371c178e0e4706a385d9c16ce2cb2d004c2e3d80130c3d29d76002610e208370b27b2d43bfe3d7f10438820dc111e084f0b278353dd0c217f6ebf8c85b415d616eb06f5830ac1c561f2b04038211c130ea3f105db824fdc7e217a30bef828f5a4c2723ef1f8f9a842fbda3f1cef882ddc149e1eff0bffbad4411dd9df186008332414e60b955cf8bc7c412e20d710f2787fdc1c921ee30b92828f4f465b9f18b7b82bbc3dc60a3d0bbf9b57da4c2e6a0f8f8f47c43eeebfb0e8f8f7bc5cd42d2610bd1828f55aa20cef32af833fbbde30b7f0feeaad44a75daef1860087ad417fa080d048683434161a0c770f478363c1bbe0bbf0fdf859fc1306f0f1050c831d42cea216d057587bac18560d2b0b2d823ed91e20b6f04cab73c6147a1ee34ad09918c182e0917068b8391c3e8e0cc706eb8349c3dae1667191887d2413e6222d0bb882f4cbb25c8f19556b9a84197df0f1e4b8833756ee21f79065faf54506a25ff10b5fa7dc43dbaaf70cfb8c358cc2be77a6d7b8c28757342169d0bd1adf036ee30b6f05c48265556e20a990b4e82b742dbae371065f85afdaa228cc0d5b8c32fd26e2e3710b5f829cdaa2254d8c9b8ff4457a21e371866482fcd2b421ee3060b8245c1c8e1f470b9387c5c1bae0d270f6b9ebe4646217490fa487bcc13e609f1071985ea418961fe9040caa44352e3b2112ff8725c7bf620d950f7185c94147a169d054c838b4182e0e17048b8345c1c8e17470fa38331c2e4e08d706eb85f1c1a4e1ed70b338c8c42e921f49050287bcc5f0209e50639828743e9616bf4988832fb64e30cc905f9b01c4147a9c710f9e832f43dfe17ff0454bee4338e3a07140f0ac1c5d6a21725054c9957c54a20cff2bd082814fff2532f3a4b859ec12720a7d06159228c190e1f877838d654c8aedb07185fe82fcc2da61ed37a68681c62efee310e038e6b8416fe177f69286fec6147ac860efd8fbec53aa28fb0f7d8c7d348abed7b147d8c2cdc15de0b6f789875ec61992644b6ba8a3d442e520a3d58207eec619920ba905db82a3c1bbe093f0f9f87ca55b62096f738887d34147afdb10bd1bb6c52101fdb1851e85f7dbb6383512ff89c8fbdb63d75132256b6c63ef20d950fa687b8d7d62455f0fee85f7d73624a3f6d7097fc4107db9b1860b8345d3cc20e4706638247c148e0a570b3385cc42e4a4d536d70827bc13fa16bd31176fac6147af6b1484085f7cef86446f5e30a8c43ed6317df6a889c8fbad6317930bdc8391c2ece16c4e358f1144107d86b1860082ff42f321f99042c83164126e0bf7051785abc135e1faf0b41a5cc42e4a98b122af85e8c100a1fa705338391c3e8e0dd70f6b8365464621fdd04f982cbc17e60e33062587d2d2622dc210f97662c6132a0a990bfc87e9c18ce0a67072385d1c3e8e17270be38349d3e62083d10206fcc63dc60a3d401067cc6143a0b2f373e87cbcbfe281e161289e4bda0c19731846782a65f94217a3051ea75450941bb31860087ad417fa0bc50be287f14104a0bb5043a829d5126217990fcc82164126e0bf70517b74c62d5e1ecf046782b3d8f420d950bfc7d4c612de09ef048f83655ca630c010f718839c971e64d9061887e9c1c8e0a470ba087b644e6189318fa6a44c3e2630cef0ffb823bd96a191318600af8c542630e410b7b82cdc1532aba0df18c29cc172a86314b18ad8c5d0620aef0f71af3436c630bbf631882dbb2c630cc90f5487fdd8c631ee34818618c6151e0ddf0f9f8300419920bfd05f98294c14e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8cf1556b5483d0d39fa9046785c9560d217a348346c1a64cda646f6830641a6147a8021531482875a0c21f2f0597b4984c8dd9fa99556a3c83df530c010664b96a41c820e110b8887c441b520837071b836dc10ee0d77057b85bdd6152173162c4a56a5f2120b89054c82e54147ab5a90bd1bd6a4555a177b0615859ec14ee5ff10b3b828753e8209b0fad4f162590c1b5a98fa6828f5034195a98ff6829dbcb5385a906c782efd215185a9a43682e2583521fd706fb8323c189e174f5854b46a43fda0b8ee8d4fe424172a0a3d7464beca383530bf305caa92a41b160cf706a782ebc167e0c7f06ffac2a42e620a996014be42560e20cdd6a5487d35154217a315569a94c2ef60cd704eb830ac1c8e0cc70b3d8291c2e4e0b272551940cc2cbe0adf292ea2d44143e0b250bbf960ccbfe20afeea54c2bbc3dc684d13529692a7db920e3d04bb832bc187eb0a9785487de57722f909051ebeca3e153ef4904776c2a63d6a1e757d14642a618021eb505fe82034121a0d0d058687edc3d1e0e2f0f6f836fc14fe167f04c1a9ca43ceab0c1577869ca78b12fa295860bc3c3f6530b9556e46eca618020bfd0b4c85e643f320859051b824dc13ee0bf70617824bc2d5e1faf0b41ae4a4119e0b957e5085e8dff821eb562c4a1ac419ba0a99629482454b4320dcee294f7a854c52c58976106e4a61b2aae290567834942ff21fa763d08391c3d9e172719f682cbc3fda0b895f98828743e5e4ebd373ea6e248409ae298b9285fe43f4e0e470b938cfb5ff82bf315314c28743e5ec25105977e8a618021eb505fe82f142f8a1fc5041282ed410ea0a757e1485e643f320859049b82fddba61fc2986008332568520d41055485d3c3fee0d950feeba3236853c42906db87b7c167eef490f37710a7cea20c015098aa0a43f6e0cf777a4834db50530b9505fea00a43f060d4f0577bd62419babb316014c7fb42efd8029860082ff58b12ddc90486834343d1e0bbf05b787b8c197e1fed5d98833752b4260a9054c8305c122e0d176e788391c3e8e0cc70b2d8375c1a4e1ed70b33830ac6462174905028256dcb421ef2eee4fb725619208eef6e4f16255aa1adc98fa6b67258b92a5c90ff682e3d8b120d7f56a8697274d92b9c8e2e4f16241c7a0c4f4aa86e727cea2a9c8ece4f1624131e09bf56a86a727f1920cc90f5ab16255aa209770427830fc115208ef05c4820942e629681155682a642ef60c2b0b3da5b2411fe4ef906bf65b278b120a1d7c4069b261992c58905e2be3255aa20e3d04bb8213c195e0c3f04df822a411de0b890b98a5a04555a1e630592824942ef608fb0ff787c7c18560d2b0fed87cec100e0b3b06bfb09441a2608ad5e848254bf1930cc962c487aa49b1a4020f464c33243ef2b0c90b5485c955e91b0c9f7a485e54136e088f04178277c147e0a734fa482e25ae919f498ff685f7bde930a735ba46bd261992c5890f54ab4243fedb749e2c4aad43ae930cc90f5a82fcc2caa1e5504aa83554176e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8257a98603a6172a91690b98833258b12ee6905d485e54136e0bb7044782a3c105e0a2f04ef8377c147e173f0f9f87ca562d2b36904b7ba32419ba0a7356d86cda772d20a3d066482fcddcd217950f2a825541aaa09b705db8223c151e082f05178277c1bbe0a3f0b9f87cfc3d169d410bd18258d7c91b969f73485e54136e088f04178277c147e173f76a86c5a63fda17df7734645a7dcd2179504db820bc145e0ddf051f85cfd3e92f908f734c30043d6a0bfd77d485a642f321f99042c83164146e093704fb82fdc185e092f055785abc2f5e1faf0b41ac2a576520a19070c824642f6a0c7510b682bac2dd61eeb06f5830ac1c560d2b0f958201c108e08fb04c382e558b12e86905f6828f57e62) (ReplayFast.packedGroup 0 0xcc90f5a82fcd8b12ee690b2a83554176e0a8f05178377c3e7e80e905e285f143f8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124)) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [84, 87, 97, 106, 113, 128, 136, 145, 153, 193, 201, 204, 213, 249] := by
    by_contra hno
    have : (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 84 : Nat) ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 204 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h84, h87, h97, h106, h113, h128, h136, h145, h153, h193, h201, h204, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R2.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b42 b43 b48 b53 b56 b64 b68 b72 b76 b96 b100 b102 b106 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x61c1a1d050e8087070760c1c041d03fe800707fb707f603f686ff437d817db01f60ef6837b40bd813dbc03d83dda0eed03760d76c15d805da1ced06760276e08ec00ed0fb683db01db61b6c0b6d01b6875b035b7c0ad812da016d0f360736c0cd834da0a6d01360e36e0c6c046d05fe821b001b61fac0fad03d686eb00eb7836b016b4135a01ac1ead83ab01ab4355a0aac02adc395807fa1dfd06560256c1158015a0dfc05fdf87cb03cb40e5a1b2c0b2d867f00cb43a5a09fc0d2dc0a5803fa1efd04960096c1df83c5a0e2d0316037ef0d160516808b43858185b02160416800b43f981f9b81f306f34179a03cc1dcd8373017341398039be1ecc0ecd036686b302b3602cc1ccd066681330233700660fa681d343698169b01a60ea6835340a9835fbc15f805fa1cfd067e027ec11f801fa1f7d07be03bee1b7c0b7d01be875f035f6057c097d04a600a6fe1e4c0e4d0326869302936024c1c4d06268113005f704260f3e801343f181f1b03c60dc682e3407183b1bc1b180b1a098d00c60f46c1d180d1a1a8d05460146e1c8c0c8d02468223039f6067c008d0f8683c301c37c3618161a030d0e860686c0a18121a1a7d0086053ee1e0c0e0d0306868302836020c1c0d0606810302037800307fd404fa0ff407f586fd02fd407ea1df40df5c0be838fa0c7d04fa00fac08f810fa1ef40ef5f801f01bd435ea0af402f5873d033d409ea00f41f75c3f781eea0fbd03ba03dec36e816ea03750eba04baf0dde00ba839d40ce8177b01de053a809d438e818eb811d001d43f6a0fb407b586ed076d41b680b6be1dbc0dbd00da81ad06ad605bc09bd00de87af02ad7015a0e5a832d41d78116b005a0f9a83cd40e68366bc0d78357a03350e9a069ac1578057a1cbd065e029ae04bc0135071a818d068d608bc00bd001a0feaff07ea03ea86f5417a807ab0f9e02ea8275403a81e7b87b503b540daa1ad40ad580b50735419aa04d408d5e00d41f5507aa81d506d560b540355039e8755035570d9e02aa8255402a83cab072a032a8695414a8167be033c02550e2a874f0315604540855002a87e503e5703ca069e86e541728072b0eca06ca816541328032bc0a783d2a0e95034a049ec3528152a013d014a0f1ee1c940495044a802507c560f1407150d8a018afc3a281a2a0515071e048ac02283c2a0e15030a0d0ae0a1402150e0a830501056081400150ff281f906f97818f02f9407ca1a3c0de587b903b940dca1ae40ae5c05c839ca0ce502720472c01c83eca0f640765f0db2051e82d9406c83acb011e06b28159412c83ccb83990199434ca0a640265871903194387a04640865e00641fa507d281e902e9603a41da506d2830f01697021e04d2806943d481d4b03520d5282a900a97f0e520652812941148014b0f92079281c941078064b8749034940a4a0924003d8049078943fba0fdc0e25e06241a25051281f7008961c240c25021282090009703e20de282f141b88138b00e2076281b106b17c1588058a1cc506620262c1188018a1f4507a203a2e1b440b450dee82f700f761ddc03450ea28151025178051079141c8a06440ddd869102914048a1c440c45c0888108a00450fc207c2c0f08370a05dc0b85f80e1076141b0a05840985806107a141d0a068409ddc03b8350a0a8501420e42c1908090a088500420f82f0782038286c1416083dbb0182076e81b743a081a0b8241038140c0a1a040a058081070141808080be1adc0add0402800107fe60ff807f90dfc82fe00fe70efc06fc817e413f003f30f7c077c81be435f015f3c05f039f20cf9027c047cc01f03ef20f7903bc0dbce0b7803790ebc835e015e601780e79033c0d3cff829e009e438f20c780479821e001e43f720fb807b9c05b839ba03b90edc066ec1370037204dd075c035cf0d5c055c80ae439701973025c045c802e43e701e73823706ce43a7205380939804e078e41c7206381a39f051c011c870e418700873041c001c87f641fb00fb3803706f6417b21f5c0dd981760276403b20f5c1ed9e0ed806d90d6c82b600b661cd80cd903ae813602367006c0fac83d640eb016b30eac06ac815602567e06580a59012c87160316604580859002c86d702d770fcc01ae81e643730173301cc0ecc836640b303abbc133003321e99074c034cc3530153202990e4c06aee0c980499044c802601c661b180b19018c0e8cf834601464123201181e1981860286404321c180c19c0830103200190ff407f4c0fd037d20be901f40ef4f06f402f4827a403d03dd3077403748157435d015d380ba073a409d208e800e987da03da40ed036d3f80da075a412ba0d68015d825a005a43cd20e680669c34d004d21c6906340234c00d03cba0e5d0fd407d4f0dd405d480ea43b501b5302d4032e826a403503d5381aa06aa434ba0aa802a9872a032a4095208a800a9f0f940794829740e50365305940194874a41a500a53824a004a43c520e280629868a028a404521c280c29e04280829001487f203f2607c81bc905e480f20772706e402e48272403903d9307640364809706b27e0ac802c90e6483320132608c800c90fa483d201d270da405a480d241a900a9304a400a4879241c900c93c149038921c5d02240424c00903f120f8903c40dc4e0b8803890ec483620162609881e890744062ef811702a2405121c880c898122022240112085c1f09c1e1036120b090184002ec1a100a12090900840f04f07040304868243f38141307ce03ce808243810181381020202400121ff00ff181fc06fc417e007e3fc3be01be205f104f800f8c3de0373a06f10d780578e02f01cf1067882e7013c608f000f10fb883dc01dc782dc00e743b3a03701d71835c015c412e201701e71c1ce00ce21a7105380138c38e018e2047104380038f87ec03ec40f621bb00bb180ec016c4136201b00d9dc056039620cb102580458c01603e6207310d980598f01980e98834c40a60126300980f18838c40c603463808c070c4186204300831800c07f440b381fa3f03e80de882f4407a03ba306e802e88274403a01da381b406b4415a202d01cd183340134401a20f501b51e0b5003510ea8835401546099c019d0f288394019470d2805288094438a018a30228042887e403e47c0f2037220b9101c80ec8c1b200b2209910f480748e06901a91054880a4002461f100f11038886c402c4780c407a741a22051009118044078441c2206101a11c00203fc20fe103f0074ec37c00d3a1a9c0a9dfc1dc00dc21ae105700170c39c0053a0ce102700e4ee08e00c9d00708127022761d600d61004e815802587805807c743cc20e60066186980298404c21c600c61c08c010c21fa107d003d0c174007421da005a1f00d00f5083a840d403543078e055080a843940194381280228401421f200f2186c800c843a420d200521e092001210f1081c706c760e2006210d108288008870e100210800843f801f8303e00de082f002c77e03c01dc106e081700270601c0031d0f60874703b0703600d608347415803983066002608147411803e83c1e800e821d4106a004a0c02803c820e41048e0320e1a400a410120871003106044000410fc007c0f82e000e043b020d8005818260006043d020e800681c3500150202810e400640c090001021f010780008ef03800e80834040a00120300800f00878741c000c03868003874140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26210fa348f26199a0da30f7e826f4127925c986c5830c2739316dd0f6982e8c2f460a230491886226d930889056e837243e112ac985fc8327a659308890f6985d2c2d7634c99f3887922499331a10b984e32613da3f889464c5f042f0130c984f98346a41931ef30bf98302c13e61ff30505830ec13761f5b12984f526173a0d9d1ec44d5266d120cdc92a4c36542dba1ed306528abc413e60a2b0bb5830ec2fb20bd90bd182e8c18fa17fd0b61832e4127a0b5505ad85dcc7e113f8984ce833725f13085b0b2d827cc1016095b0b5d878ec41113d898f24838cc19960a0b05dd4e6266022080094c4c388c1a462189849e87d0c1c652e8985ce833726d1308890f6985d2c2d7632899d7887922451308010430825842f01348995e08e1c2491308010f3087e842f0130898bb982d524113394112984fc263fe609bb07194dc2616e60e329384c7c14110a0bef12b8859ba4613174705bd8311a5a131efd0b7e835b24a13085b04f98256c4ba23ff09084c291c3c713e09842d8596c13e6080b04ad85aec3c7625309104c5c242e520cdc9604c300412721e39058c82d641a8130098f2482c442f013ff18b6e8296c2cb61ff30405824ac3c7631f091f8c5b7417161f8b0ff98282c1256093b18f8c2f642fb217a305d185ff418fa093c9d78c21741c652af1840085b743de6095b0b5d894c42c761ff3049585f6417b216e90f7485e044ee30859049e4edc610b6165b04f98202c12b616bb0f1d895c64ba225309cb8c5f341afd29718f24821c43e11217184f687c227ce3089d07194b9c63de209ed0b84499c611120c8906ca829442fa20af9056482c542d921e489c38c322418d20a690564481c62d920ac89fd8c30043f82082113d8c29e42daa087895d8c36543ff20c05050282fbc2cde25b1848c824e273630a750bfa4a6c62f460ba3066185b0c5d6316dd0f698388c1a462ab1849e838cc16b61ff304dd4b2c62d920ac90be8824c271630b1d046e4a2c611120d9505d485ea43c912f318ba58232c199609f30ff98282c18760b5b05dd894c26a631ec90bc2494c62dba1ed30bd182e8c198616c31718c24f418460e329318c58ec3fe6092a9518c27cc145617d89118c7a8443013c3186ca87d9415d20b550bb5823ac13e61ff304ad824ac4ba209d893e8c254c77a328d10b1d4af4613e6176a99e8c27cc17e60b2b05558d74616720ab892e8c5b741106311094e8c24e42c720d05056c4fb4617e60e1a9768c216c18b609f305f98206c1c36088d06264f3463c9216510bc04d34671c2095a9268c216c51c2165a9468c7fcc197530d1851482cb241a31ec314c082244147627519750836e276a31e3b15a8c202c2cb533518ff98296a46a30b9d0f244f54613b20b210bec4d5463fca0c7892a8c27542da5395185e882fe252a3090d0586830b43ee93e518442824e25ca309f30b5582be24ca32f911ad085b4c3fc61e9e9128ca6846b013c518b7d8359c6b0134518f798302c13e60a0b061d87d6c47813f918b5e8be4613a635a10b6982b4c13c60c930b5948e46100216dd0fcc85e64127a178114c8c7d6c63230a0b0605486463ef608171ad04ba463dba0afb138885bec1ace16bc9948c20042dba17810f798302c13e60a0b0b85828ac3eb60ae1049e87ba42fb1271184e9879ec2ef6356104bd87dec192616e7040b85acc13c616d29888c5a0c127921119750838aa7c2309f3061d4b846185a1fd10b984984610020d950fd482d542ed608eb04f987fcc3de6092b05ec8c04618c20d610bc04ff867bc209d90515824ac13e61ff304ad858ec47813de184008bb844782095b0fad827cc14160a2b06058f3825dc30801061d858ec13e61ff30f79824ac79c31781046082f6269c31ec31f508a60271c309f3042d4a38613e6080b04ad878ec47812f61901085daa6ec30bf30f5549d862e320b1915b0c5af43eb20d4091b0c33ac2f46080b0f1d4d5863cf6177b04bd87dec2dce08171f30cd68415a52e618fd48223a6cc335a10b69499861a82179105644a9863f221fb89930c5b742d56095b049e82bf413fa1f789c30c298416c217809830c211c148e097b0fbd85f9c104e3ba19ad0828d257431e3b05aa8202c19d53da1856482f44584135a184e985bcc15e616b294d0cfc043ccd31a184bd82fea43430c3b0bd14fa86644209b89750c2fcc155536a1858c85c6476413aa19b10835025543085116904ca863ef61e669150c322417f617fb04bd82dec120e1747056487f943f713f21860087b7412320d191d90c3504564316bd057d85bec1acd3d2184bd8299a5a431fe50b3c4d4863d2a0ac89290c280413213921849e8a48613e6095a9890c2ae42d721ec304c84b886108e1e389b10c79ec4c43097b04234e8862d7217a31910c2aac17e60a3a9e10c7ef412a52c2186448241c3e8e0ac90f4a87be2604309c51010c27cc10d53fc1871182e8c3ef20c3b04f985aaa5783097b04834cf061ab216bc91e0ccd042db93dc186ca8201416461f7892e0c7d642d7939c18f6e8290c3f0616bc90e0c20042dba1ff50bfa88b0417fa17810b5a824f2458316dd0f798302c13e60a0b05f5830ec3eb617f505d185e8c17fa087d049e4ed0618760ba295a0c5f3417bd334185d185e8c144608c3049e4d5061a82254184ac878e2728316dd0b818320c1279214185e882b227c8308890f6983074143a08dc9d20c36542dba093d0bfe8376417b21f25050c4910611121ed30619828cc3c9120418f6e835f415312f81860087f0418423b818f988f604161933818b98834347b031ffb0fbd8349a6b031edd042182e0c2d7929818be687b0c2f4521818fe68260c17e92e81862185e0c2d792681867d8591a75031edd0f3d82bec12f616fb04238359c12720c430b5e4a2061a820ac90bbd8fc063ef60b069780c300419120a110708824c256031edd0fa28351412fa1e850b5e87b1c19f609669480c7b743cf608fb057d825ec19f616fb04e387b1c1ace1e850b5e825f4168934018400822243de6174b0bc085afc3c91) (ReplayFast.packedGroup 6 0x173106e685f7c191a3cb51d9a8f6d254eb093d17588356c16b60bf30ff987aac3e562875869c87de260eb1ed3059585aac2d760d3907198eed61a461f7895dac348c1c6533b58446827cc10353db586ca8797414ba09cd0647820fc3f5209ed04f882c8c19ba085b1d2a827cc1626086b05e24f2d63d3a09cd04ce820fa496b16dd042d8316c13e60bf304ad8386c127a08c306264ecd63cba0c2d048685974125a1f6c969ac322413a61f91048c824e4188e223505bd8259416ca17470fdc4e8d612721e3906ac8fc82446b0c0104238291c12f61f7b0f3d8241c3ff638d4901ace5041906095b04f985bac14360db50bc64cf56189a3ed1062d4f7563cf6177b057d825ec3ef616fb0b738205c1ace26d4976ac256c71c20adc936ac7b7413a635611ad082a4c112616d30b5e8278c2d6538d586a08e1c43f220930906ac30043dba09d30f318258c3fde0cd30b738379c12f60cfb0f3d8591c72ab25b106a04a5561a821f190b5e485562cf21ed504984b95616f61ee69b2ac34142e0a0d6e9d2ac7b4c10b6165b04f98202c2d761e3b1c5449156100238251c8a8794412a222950bce835344d2a2d650b5d826ec177609f30ff98282c1b160a1b0bf98332c2f0234290fc6833041c612695844487b4c2e3a1f1d1ec448a56111216dd046e87c743c92174b0fa58232c13e60bf30ff98336c18760b1b05ad8368c728209bd0b468360c3dfa1f4c9c8ac36542dba1ed304428d1945aca171d0f8e838cc2f3a0cdd1272826f42d1a22e504f98336c4fca1715068a8327c11be09a5130c49f962dba2de50f7e8fb943e9a20690fa54b7962dba093d06c18356c3f260bf3053d823ca7dcb16dd0f7e85bf4444a08f30b8d8202c2cf522e58b6e8346c12b63a290fa64939611120da3061d827cc2e960c7b0f2485d443e520c9f047987e944c320b13046f4b596100216dd0f69823742f3a0d4d071982b0c1b460a3b05f987bac1c36178d062682ef458cb1ec106da4d19610020c01044485b742d761ebb04dd836ec177609f305f987fcc10160a0b056585bac14360c3b04c587aac163617f305ad822ac19960da304de87b0c127a0bef069c87e9413fa1efd1112823743f3a0d4d0f248c4941c420a0105a88327c524a0d1110228350412323e51118489ec2524b0db50fc64c49610020d950bc087d4419221f790fc682e541b8208289112c22243e3a168d0f24822a43e993825840083004111216dd0f6982c8c14460923065185d34169a0c9f046e834142e3a1f1d071985aec13760bbb04f987fcc14160a1b0bf982d6c1996093d0f2482ef41aa21fa5042685e041a220b41054882fbc408a27c906a04ed162dba1f030541824f412b60d5b05ad827cc17e61ff3042d830ec163609bb15228248c194637789522c7b4c1b460ac3071985e7411ba168d066e82bd43e99304585d988462408b1e7b06bd825ec16f60b470463831e42eaa0bf891c2c20c4110a0d7f13028216c18b6165b04f982fcc1016174b04e58346c12b616bb070d87eec3c761fa51c42883a41b4538858444836542dba1ed305918288c12460ca3064f824f41c660bbd06de85c7410e6178d05ca87b94129a1e49130c82aa417e208de9302c22241b2a1ed31f1c82c8c1446092306518327c6ef23e791b7c85c743e3a0e330b5d87aec177609f305f98282c14360dcb06658fea43c921fa5130c8237c122a0bf105544dbe63da608dd0fce82534189a0a1b070d8246c13e60bf3040585d2c2d760adb043d8a4a41c6537798b6e87b4c1506093d04ad82d6c13e61ff3050d826ec1c66171d056e85bd441713e79844487b4c5f72095b05ad827cc3fe60a1b066d85eec13760e330b8e8237415ba3fa905e48a8a25f73088906ca85b743da6093d05de836f43f4a2619046f8bce413e60a1b105c85c743e3a1e8d07198fea43d760bbb066e82fcc14160dcb058d8332c119a1e49048a8c3a2417308dd04a685e325e7308890f6985d2c2d760e330b8e823743f3a094d0f2485e341792091b04398202c10f53e39844485b743da6259906888faa461520bc90b4885b242f920c910bce82fbc15ba0aed18ec838cc15860da3061d828ec13e60bf304ad87eec10e60dbd049e87c0c59b131d98b5d87aec137609f305f987fcc18760b1b05ad8368c131a2628966cc200419120d950b6e82b0c1b460c3b051d858ec13e60bf30ff987bcc1a160b2b0b55821ac12b61fbb044585b6c2f020d391ca0821cc2ec60dbd0fd28360c13fa1efd0b7e823e4193e2619046f8b8641bc20d210b9282f14142a3d9904bd8241c3e8e395105644f666168e16e712a8831e24b33088906ca85b743da6221904f9830ec1b4609bd056188c641c66179d046e87c742d1a0acd058d85c6c17e6080b0fa58356c2cf61e49049e87c54663316fd047948c663d7609bb05f987fcc16360b5b131485a344233099d046e4f866172a0828970cc26842de2178e930cc7964192a1e3919e4827e2443308010444836542dba1ed30ba58272c1a36095b0b5d883a41b460a3b05f985b2c3dd60e1b1574838cc2e3a08dd056e829343f3a16f505de879243dca082906e0836d255d3088906ca85e7419ba08dd0b6687c743c921f151874c36b4155120e98b6e87b4c137a0ac3049e838cc3dfa179d0b6648da62dba1ed305118248c1946093d071982ef442d3171d05264f9a610021ed30b858362c14360a310f7085c847f5208dd0b8e87a341c6608cd0f5d881a617e60b1a9fd4c22242dba1ed30fce825343c9208cb066587fcc14160b5b05dd824f41c660bbd0b8e85e327d5308890f698c2a42f3a1f9d0f2485d2c199609f30505830ec177638a986d18a2a615860e329854c2374171a1e8d06d182b344e5330c9061d4eca62d7609bb04f987fcc1b1617f31244828c24a5316e50b5c4e4a63e2a08f29494c22241b2a1e49196487b9454520adc9314c8f242db93a298f7e824f2545316dd0651821cc18a60dbd06c14d0a6100208890f2882544601130298f698248c2e9a0e33044e823724f93095906fc878e46793)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca31f3187ebc12fe17df12e88e1c412b60b5b04f987fcc2ed6085b0465826ec1c662119044e87ecc3c92092905648bbb43fca093105fd8201c3d1e097b067d832942fce0c2705aa8d684142a0a349f31c5b743da63ba304ad82d6c13e61ff30b758286c10b609bb071985c7411ba20b919468fea4177a0c4d0648836d2774716dd12e8824f414de0daf055782ef41b7a387110518d28c13e60a1b061d8c6743e3a3fa9066e8ca8e13da090e9151c5af46b420a9305694d28e3da616bb179c838cc2e3a36f89051c7b4c13a6085b062d8596c13e60bf3040585aec1c361fbb0f1d838cc46d21eb30b8e8344461da09310bb282fec100e097b067d85f9c184e251c9611c36542dba3d431da18e70c10b6165b1d2a827cc10160b2b04ad878ec1a7225d106d182abc137a171519304e70e111232c312e882abc5dfa0a890fce85d447d52345d046e4cb0e12b60d5b05ad827cc17e61ff3061d8ce0c1b960b1b053d8232c1376344306d14ed0e3f5e25d104ad827cc7fb93d438f3c8b60c12b60d5b05ad827cc17e61ff3042d830ec1b960b1b053d8232c13760da319c1886f46887088906ca87b4c15860e330bce8aba411ba1f1d1112879243e2a23dc99c1caef419ba179d1b564b60e4ba20a6f06d787ebc70e21fed0600822241b2a16dd1b7e827cc3d16174b04e58346c2d760c7b12018596c74aa080b0bce878ec1b4609bd1074824f419fa16fd047987ca41a2a1f510f57838844c0609310fc8835042ef6219117484980e3dba0bfb0ffd825ec3ef60a670bf38279c7f2124038444832243da62efd049487e74159208dd1d4e821442e3a1f290498838cc17f61ffb0479825ec3ef60a130bf38279c7cc12efd84ce88a526dfb16dd042d8ebf619b60c3b06d1826f41586093d0f7e8267411121ed3046e88a5419ba285d0b4687ca43e9a27e5058d8c5b41c653d7d86ca85b743da60ba9042a859545162174b0fa58232c199609f305f987fcc14160c3b0bdd829ec16b60bbb12e887ebc781a0ac304618328c1c66093d0bce8cc62577b085b1ede82b72477b09bd11724f6f62dba1ed30f6d830ec1b4609bd1c1e4c6f6152616bc90dec5b744fba1ed2975ec9744507a095b05ad87d6c13e61ff305058362c11960c0b101e4e2f63dba09d3071382c9c12f60cfb053385f9c1bce233d0b5e4ccf66a7a0888919ec5acc6b421f1305694d4f612a230290f244e4f63dba16bd17468cd7414cd3e3d86448274c1aca0b6506d789b747f5a09590f1c8cf243df1343d854187c0c1279383d85d98270a507b25d114c888a22407b275d05184ff762dba1ed3042d89f763db60c3b06d1826f443b923dd84d6823ca7bbb09d305338799c12f61f7b0b738205c7db921dd98228270a7dbb35a10b598224c15a526dd8ffd8d5744c9a1f7b0fac8842279bb1edd048382c1c45da097b0fbd8211c3cce09390f1c834644b81275d9a14838c276bb090711768cd7612f6095917104f5762da62d5d8bf185af26abb1edd05fd87fec12f61f7b05338291c7c3a16bc9b2ec274c3c72084704bd87d1c2fce17f904ca85aca68bb171d110c8f84450bb0d950b6e87b4c1b46229504de85a34127a26290b7e82c6c2e360bf3040587aec2cf6392907194c6762dba328d06d185e3414460bbd049e4ea763da608dd0b8e838cc12462ae8964ec362c1436085b061887c447d520a2306518fea25e3b097b067d85f9c1bce3e60958ec5c744231331d866e85e743f3a27ec968ec37a41279351d8bc18e8d24a3b16b31ad0826541469311d847e82dec2ecd3e1d868c824e25c3b0d9b042d8b0724c3b0a3b0f1d82fcc10160b9b0b2d8b076193a08dc9a0ec5a841551241d85e385f1c12f60b7b0fe387f9c77412fed9e108270a6fdb0bd1103849fb61876216d04f98cb2267db097b05e348fb61b2a0af10554879b4122a17129cf6c5e741c6529ed857882aa263db0d95069185c5419f12eed86448214412fe17df05644abb611123d490f6948bb6180209070583825ec3ef608470bbd8e55261db16dd0fa18ffd42f452f6d856e833741b3a0d95134a82ea45d11236d8f69830ec42da09f30b8e85aec1c65296d94588337262db0bf30f5d485b618761e3b04f98202c2e96165b145882b7264db1f1d1b44489b62e3a0ac3056e8ed443d45246d86f882aa270db16dd0bce823cc3ffa16cc9fd6cb6b43fda20d49bd6c36541aaa28b11f5682e8a675b0cdd056e8f6b61b3a269496d6cbcb43fda2ff492d6c378c2d6539ad84f98792a535b09f104f98792c16113ead9f0885d2a5d5b38e1066e4dab674aa26ad866e82b743f3a26949956c36542dba0d5514588368c174608cb04de87fcc16b6093c9f96c214415912f2d86008322413a6081d048e83474156609d70617830fc3d7e0bff069982ccc759a084706238591c4a1a097b05bd833ec3cf609470fa38339c15ce174706f3835043f2209190598824c4186a08d50f6a87ee43e720c2d0f6e8228c731a0d3d1a2682df43e4617ed0fa985fe43cb20d929d66c30041b2a1edd049c878e4746a3f21048c87a642eb20e0306818227c1a821f5f0402838541af60b7b06538273411fe0bcd0591825fc691a0da3061d827cc165616ab143a4993618020bfb0ffd825ec3ef61e7b05238e552689b0c010f6e834f41a323a81049c83504148e1647128687e443ef60cfb05be87fec1bce0931061a85b4a731b08a306238943416f608e705e14ba363dba3f210b5e824e44c420a669946c216c187608dd04a68368a691b0d950b6e85d0c11860ac31286824e43c723a351f9087a642eb2089f067e87d7c100a0e15153a494361802084706238291c12f60b7b0fbd879ec2e8e1ffb06a087e44123221549e06c5b743da60da304918288c1c662695049e8ffd61b7a087297fac300419120d950f6e8274c5a6a0d410f3d835ec2ef6097b05bd87dec17f60847071385b9c194e17a7063387c9c12721e391d1a8fc841c321e990bac8240c1c060d031ab082b4c19a60865051f82cfc1a921733070f8367c3cbe0c350402838541a4a) (ReplayFast.packedGroup 6 0x3fe09823c22241b2a16dd04ee8ba1c3c921f9d046e85c747f7609230f8a891ec11e63fe1058982eb42cb2175105544ba1e3e3a08dd0bce8b21a750f095b16dd8ca1e13e60ac310d04f21e690e2c87958e8feea690f08010444836542dba1ed306e98248c2f3a2dbb05d18237418760a3b0b1d878ec3e3a09f305f987fcc1016174b04e58346c18f6090b04b58236c1676088b0b35833ac3c921f150479891ec2f0227fb046185a34127a1ffd0fa649fee57f638c916fd4afee2dba0e13049e87ad474f52dfb8400836542dba3afb05e082c4c1a26093d0ff487a945cf60b549d7dc365461f60b55068985b74127a1eb50f3e8b9ec170a2b7a987dc5b741a26093d0f5a879f42dc6098515bdc5bb4175a09ad055487d3412a21e8d04f085f0252f70d9505aa8279414e20c44973dc5b8c13ca17e90f3e4e9ee1b2a08530bc982d543cfa1fe90bf48279248f7080106a88d0742d99307b866e85e744d593fbb8f698b6ec1c6623c11f0885aea57770ba30479830ec13e60c7a96ddc7b4c12b60b5b04f987fcc187609bb1f5dc2e8c5d77092307194daee100217d904ec82c84657717610bc048aee100217d905ec821643f32178104f487a7a617739890bec895241bd209e49b9dce6242fb1273b840087b4c16063b4512ed897441106168304ad82d6c13e61ff3065585bac14360c3b0f95826ec607632c304918328c1c66171d1946882e458ca0c4c981dc36543da61ec306d182c8c12460b39071985c742dca08dd04dc85a447f5125db8b6e87b4c4c56082305918248c14460ca3182989ab415da245b149582ef41b7a34a304f98286c4172171d134a825741c661ebb05f98372c18560c6b195187e9418021edd1acd85da43ed208e90b67838bc1a5e08af06a7858e459e608850509898643e9e2ceb07074916e10021ed31ca08256c16b609f30ff98286c13760e330b8e8dbe4651a20b90f60880d26b370c010b6e87b743da60b93149587af4177a17bd06de8d28c13e6170b06558286c4172171d134a825741c6609290f5d826ec1b760bf30ff98202c16160dcb0615831ac3d3617f3064d822ac145a0b39195187e944bd617350f9a8377c1b7e17bf053f8347c121a0885071382c9c2e4e097b067d85bec2fce0de70f238d6843c720ad30f2c8284c2d1e2ceb06af497ae53d638c9049b4a7ae3dba09d31e758790c168608b3065987f5c470a0a51122a48bae3cb21e389e75c221461d52ceb840083654122a172516954a3ae3eca16b89875cfdac41d709ed0b8b4fdae72d638c904008c6ac2f023cab05c788dae74d6356b1939823ba6ad70c891ed98343a72d708010f6e8274c12c6307304f68c6ac795617809d35c2004180231ab0bc082d0479563fab04778387c727a09d11d508d4727f570c011dd58350413a20b0e9dd5c7b743cf60afb1ab0825ec2df6084706b3878e4120616bc98d5c200414020d510f3a837c41bc209a105b682aa4158a0c589e55c2a443d712cab8f6e8241c160e170704bd87dec2df616e70f338305c4545272b840083654124a0da50f57824545a570cf105e282aa411420a589495c5b74127a0d8304ad827cc19b5362b84f6833724c5729cb046e87e745df9322b8f2e85f8c2da60cd30b7985db42d3a33ca9415c7b74108e1e4704bd85bec14ce17270b5e85ed4121933cb8bf1834b247971e951ad94f72e1bc62dcb8b7385b4a6b970939118487ee273970de30b694a72e2dba1ed30b8e88acc6586274b1b56838cc12ba16bb0f5d82eec4d6609f305f98282c18760b1b06658368c137a3a29111249d2e10020c0106ca85b742ce6179d066e88a5415da09290f8a89acc14a2175106a88a6cc13e61ef3063d85e0411e60b41050985bf4127a1ebd1cc582bbc1b2e16b70f2782fbc195e1fef06f7823bc1ade36550fd28d58459e635409cc5c842c2cde1e97065b85ebc12de0a4f0537836bc3e0a388b0bea8d68440660c170b7d85c1a71170c8904e988c2c159225b305fd87fec12f61f7b0bf38279c6215230b84e98241c2e0e097b0b7d85b9c182e310b92d685d4a421736550600832243dba37f31cf985cd43e6a1f5705bb8377c1b7e090d07138349c12f61f7b048387fec6b6537f3860087b742ed21f690b67838bc1a5e08af051c87e9459e539f38644893cc5ce617490fa482fdc181e09b70fd28b3cc3c721e59058987eda59e70847178e8591a49e70c010644824443fae16370bcb87e947ae62f011db9c7fec6aba1f7b06ac884227ae71edd061a8235415a616e704bd87d1c14ce33c10f7c4b9ce3f4a307311398f1cc3c7e32739f1e8387a44e709ed05c74f1ce3dba09d311d98790c12860b43122a4c1ce3dba09d30f31883542d3e0cd304ac8379c4d021e3891d9c32247b673cdd136e8d6ce159225b39c3882144126129b38b6e8336c18760da304de85a344fc926b3942e8c2a4187609f3110c48ace1b2a1ed30f618368c1876331d04f9825742d762295071987c54100216dd0f618368c18760a3b0b1d827cc17e61ff30f7985d2c13960b2b068d831ec155616db1574823cc2ea20d510b7e82ce42f022de5054885ef43d7120338b6e8f5f477c62ebd0fd78c14c69a632c316e9827cc75f92dd3844487b4c2e9609cb068d85aec45a60e330b8e823745aca1f9d110c87c443c9122d38bce8aba412a222949a69c200411120d950b6e8216c18b6165b1d2a827cc17e6080b0bce87bcc2e960d1b04ad85aec18f616cb0bc5878ec1b4609bd1074824f445ca1e5104a88d0a42dfa168d0bc0879241c6208f30fa08f86260a708010444836542dba1ed304918288c19463b13042d8316c2cb609f305f98202c3de6174b04e58256c2d760e1b0fdd85e2c3c76093d071988da42e3a17111a1487c4461da17810518879247f520b95069082aa2762716dd0f698f04c127a0bbd06de8d28c13e60d8b050d830ec633a171d0f8e89a541c66095106188eca42e223e689e09c256c1ab60b5b04f982fcc3fe60dcb058d8232c1376333d164e8ea7277c708890644836543da62c2305918248c1446))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30df0637826bc2d5e243717178bebc48ee24d10b8e8339419c60bbd1bdb4c37e7312375f1fafcd4dc4ba223609bafc942466bd275f8bb58216c6a6e335f9f20890da46bf16dd0f69828f42c7a086306318298c18660a33041b85fdc1bba1fdd0fe98c7bc673d325f8400836543e3a08e506388211417561fab04f987fcc3de6086b0f658f7bc10520c910bc04ce7e575e0889100f82a243e3a329e92cfc30043dba0d05049c878e41ab2095914aa4da7e14ce3ddd04bd85bcc7b95329f86ca8267413da38c910b68216c14b617a304f987fcc2d3616db0f368360c13e20ca5168f8337a463f085b12d7879b25a3f08c504448365413da38c910b68216c14b61e5b06d1827cc3fe60a0b059187bcc1ad60d4b05758225473120b5504e487c22403f38c9042d827cc2e96169b122087e7413da0af10f364f7be2f3216f106e24d7be19e209c492f7c5b1c178e168505124c7be11120d9505f685a942ca608bb065d827cc3fe6174b052d8337415ba1f9d1c77c7c743c9128ef844487b4c525e0c1d0b8e87e3c3c6e0b17044782a3c7f5d236f86d189ca43e992d6f8f698256c16b609f30ff9830ec13762ab69f37ccabc2f452e6f84e982f9c182e233c9d37cc9bc3db92a6f8b88838c264df1e7b057d8eb5c6ac2097b0b7d82bcc3e2616e706b38f5727f5f243717d7cfabc3da537af868d85aec5d761f4c95d7c26742dda0c751c57829b46b5f085b12d7c27cc2d3539af8b74827a413c931af869287d9416a93eaf842d8596c13e6080b0b5d878ec556d32af861d8feec13e609230bce8346c159938af8b768fe22515f1edd0f3d85dec15f6097b0fbd85bec2dce081706b38d684625e0ad31d6b85b4c3e262d5c9497c23d4445d312f974087b72425f179906cc822525c5f3a2f123b890da4c5f2cf706264e8be15062a2f9268890da645f25411d1a488be141e282e9e17c94a41b292c2f86da82932685f088905448975c3d21282f979b82c0c4bee25cf05478ef3c4f9f1fa504874ef3e2d061f8f123b8f9043c6e0b17044789cea4b9f1f8f10e74e73e122a0b5494e7c365415d228ea90e7c8d3c2e061e8306418d1dc100216dd0f1a8355c3cee16df0b5f8ccdc14360e1b04f982fcc18b60a3b046e82b741b46179d06298d28a469f21190400822241b2a16dd0f698216c18b60a5b0b2d8796c13e60bf30ff98202c14161ef3068585d2c1396082b059587c6c2d36173b0b5d85a2c15560e1b0fdd8222c2f161e3b05758d8dc666e0da31a9b891dc16460923051187af42d060bbd0bde82ce42f1a0a4d0b8682d34129a1e4d07198c3b4172a1ee50b728d43c1202210f0f2482bb415520a2d053682fc42e25350f840087a4460a60a310f8087b82421f08010444824042e221e490494828b41c1e0b8f042785c5c2f1e168f049b8343c121e170511b54ffde18021edd0b9a87cd42f5e0d1f06af8243441ae17270b7d8791a4bef080106ca85b7418aa34f707008240416021f8f1a3b87ad42d060dbd04478deda59ef3ed1051d4d3de456e0bf30b4582aac1c361ebb0fdd8d8dc666e1f8f044485b743da6347705de836f42f7a0a4d0bc6821cc2e1a21190b2d8202c3c760da30491838cc3cca1e890b5c820c43d213477908c891de2dba085b0b2d827cc1016095b0f1d882da6f6f3db70bc68386c17e60c5b1f208976a7b6f1ed30b868ca344e7609f3062d8596c2d760bf3040587eec3c760873155bcbaec1b4532b794908e502456f0c5b108c4f2de2dba0a1b070d827cc17e6095b051d882de127a0a2306d14bcde2f461e3b04058596c42312b378bfb89102666f08010b6e878d41a6a178c9a9bc22241b2a1ed306328299416a92137840085e343d820c4c9b1bc2004111217e1060883132646f1f9905cc82252786f168305f9828ec2f452437983d82bb45eae273b1c648283a7faf086b0b624bf5e111217ab0f758386c16761fbb06da821cc149a35310f714975e12a20a309cebc2b843db129d7855385f9c1c5a35a10b9685b4c5caa0ba69d6bc274c3cf6177b04bd87dec2dce08170b598d684739528d79fab8311a61af2cf3106bc341445d53f5785bd8371a5eaf08010b6e8ea1c798e3ba71d2b8dd1c2cd21e6904b4835a416d20ccf0f67830bc125e172f068085f74674d3a5786ca87b4c124a1795062a8bc5c68a23c8711e082a943e4a0c3b051d827cc17e609cb068d85aec18f608db059d8965c563a0e3292cbc2004111216dd0f698374c1246179d0479823743e3a16e30f24891ec2f020d1305d6826b4127a0aa9111287ad417d21e7c978bc20042dba1e6904b4835a416d20ccf0617824bc2e5e0d01044085f743dda38c91323822243da61e490fce823742e3a16ed15b385d3c75ce0dd911f3838cc2d7609f30b858362c18760ae10bd182544171a0c3091f3c248c17460c3b0b1d827cc3fe609cb063d8222c11e60ae105d68254415513ae78f698313c50ce164304f985aac2d760c7b1ee0838cc129e092306828796411e61e3905098b3ca56cf0d950f6982c941a4a0bf1062782d3c2c862e6707198248c16262bba9733c5aec3d7609f305f9830ec18d629810be28593c14260e1916798f94250cf084b05d5829ac1a761e710f5282b8c14893ba78ba58ca1c6b4d33a784ec8313c563a1eed17534d69e3da6174b0665827cc14160c3b05dd8faea5d4f088906ca87e946a4e09230bce82e8c11ba0c3b0f8e827cc2e9616ab063d879243e2a08f30fbc8284c129e0d050b218b3cc162622eb0ba74d49e3da60e330b5d87aec13e60bf3042582eac3cd6176b061d834ec16360ba314c085e8c1646164f04a78d954133a08dd0f8e89a542d1a0ae30b218b71c13ca0c451c64879c25b8f088906ca82d543f0a1f29048a82d3c119a174f070c821d43cb20c39167985a4c50553cc78f69828ac125609f30ff985aec2c760ba30bd18248c51513747844485b7468a23c8711e0830ec13e6174b04e5820ac1a360c7b1823824f414463a470f248991e3e3a21189d23c36542dba1f9d046e85c747f761f15123d823cc1006) (ReplayFast.packedGroup 6 0x4e8104e59b546191226dd1e6e82b244b660a5114f65e54611125591054487e7482a23989274087bca82a30d9528c082004d7227c510515838ac125609f305f987fcc3de617ab04b5823ac2f0239af14bd5f14610020bd90bec9214413e61ef30bc08e6bc12d60bf3062d8e32290a308010f25879ac187609e51cd782e8c1b0a17810591824241be60cf105f9830ac2cb16b91847883544155209cb04f98792c14561e6b048485f64eb230d8504f255646100259112d48891042e9608cb04f987fcc3c960a2b0f3585fcc13ca398905ec85f641b0a39af04849ea4615421780ad48c22241b2a1f1d04e482394179274913f88824acd9231ff3052d8e322e9230d611cc487bcc13e616eb050d8216c18760db50fc682374129a0ba2bf88c2f642fb27d1104f996c44aa220b2305d1827b442d95b1184008280415420a19048487f2c17e6094abe88c20042f960a1b042d830ecb5c155118415821ac2cb209f104e256446a3020d94b488c32242c860b831ac0879bc14ce16670f338259c1ace097b05bd87dec19f616fb05fd82d1c138e1fc70f7d82e1c118e0b0706a38205c3d8e0afb1ad098b842eca5fe1049482b243e0a25b30428828d418f216f90f9c57f8618020c8906ca87c14146a59e1122085b2411ca0ac9062f82a542d521e950f548204c3d0a08d90f9c85cc42e8a3fb1040685e841a8159e1864485d2c119609f30ff9828ac187617f305d18e624164617d9054f833a43d2a3f2d0b3c56b8611ba0ba3050c8253417821f8cb170c32241b2a0b55130885dac11d60ceb0f4c827cc3fe6080b0f7985d2c12561e3b1cc482e8c2fb208230591833a4153e090525b0891042d920ac90f4a82f442ff14b618644824a455420ac8b1b0cf5441001436186ca95484175217a90fd4821a42caa4a610bd1830ec13e6174b28b0820dc566d51618400979842d021e8120d057986acc20d370467820bc516156618400906843cee16df05808320468014a618447820042dba6ba105c0879a41ad21f17069b820bc165e0d010bee8a2c42e9609f30545832ac2dd60a1b042d830ec2d720da30f488248c4d2a0c4d052682534ed42175cb5d0c2004b3420d570f3b85afc3f7e0b0106408d00413e60a1b061d8ccdc1b460923134a566863f1e41a0b4d0c78e441ae1e990f628337ac34309f30ba550686111e5ea0bf50c2ad42f015ea1a65082d741b1e56a0bb50c5bd41b6956a1b15085e8c14760bf3070d8d8dcce414aa1849e8200c18060b6cb150d9c84100208890ff083044e1414ca1a450822242dba1ed3060e828741c3a6f410bae52286162e6720b850c5b746c6e0a1b048d8f2dc13e6080b06de9b00410f60872b390c78dc8e4308890f2485d2c11960ccb1dd3827cc3fe60a0b061d85eec16b60bbb1e065d486687a16dcaa90c2004111228ef11af9508413020d81065882ac43f12084906ca9888418aa09ed261085b7415ba0c5b123b8bebc49a20bf306de87eec10e56221a610827b4f8430b092e10c2b74d843335106a5530862e3a2faf1c64550861002088906ca85b74a98216890f44826243e3a51c105c0879a416d20d010bee830f4486e0c5b052d8596c5f5e0bf30ff98202c3dca16db0f1d9b7042f455dc18b7087c22db830b9332e0823d41b0555c1863887b8acb830d9506528260c5fad59c184f882c22d38316fb0b8382b22e3830c710bc254706b18224372f6082c0c49a15ec186ca85b74486e2e2f123b8bebc49a20bbd06de85a0c3dca37b6b960c241c5956097b0bda8389c1b4e1fa70b738c8ac121954c1a8009a3042dbe16bf2c60ccf7c719168c1844485b743da67b41060e83874105e3e4137a0c934418b6247705f982ef41c36178cbda0c2004111216dd0f6991e043cd2096906b487c5c119e0d010bee830f4486e085b062d8296c2cb62faf04f982fcc3fe6080b06e985c742e9609cb0f8d85a6c2e76168b055587bac1c36092b0b6d85e2c3c763a550f248f0bc2f461f9d2fc082e4c1b060ded30208d0bc189a0b4d2420c28b447d9704186ca85c9474fd6041847087bd43d220a4cafc0c3654194a1ed904c187d843d222c2ea3c0c22241b2a1ed331808219418ca0a650f328295c3cae0a77061f858fc1a7e698104d7832947ebe292113af5a6061b2a5e810b929460616aa0aeb05058796c71915e818b2f95a048d014e8184f99da0610b638c8ab40c2c0c49a238c8a340daa04143e0b2329405aa06192a0d050f2c97202a5030da30f1d8202c2cb638c8ae40c36542dba38c9062d8796c48ee24d105f98282c2f7a0aab057585ae46a6e1f6f04528267c1c320de5061c8211c148e097b0fbd8241c2fce08271ad08e1c4146963018444836542dba1ed329008b8bc486e085b062d891dc49a22faf04f982fcc13ba0bbd06de82c0c2d060dd30b8e85d2c13960e1b1bdb8e9543c92178d05ca8fea4169a29eca900c2004111217e106089e00471916c018f698346c2d760e33049185e74159978018b6e891dc5f5e09dd0b8e892d2a00308010444824947dfe16810f4087f8418220c4905248b7fc3f4a169696ffcc7fc2e3a3637070d8f0dc796d31ff96b7897447cdd3eff903f899fc4ebe09f30ba58272c1056086b04ad85cec7efe2f7f04678597c7ebe09a504d74fdfe1b4a175e97bfc22243c921f9d121b8596c10161e3b0bd18368c164609230511885fc1b4a174e90bfce5044ba217130fd289caa4cff0da504af4e9fe1002088906ca85b7412d20b690467820bc3c920915067885b1240ff08010444836543f4a17a5135f82e04119e082f05a789d7c486e09f30f2d8bebc2e960a0b06728792415d639ce935fca2fc4ebe25df04f982c0c3de6095b186f831bc135e2a2e945fc20041b2a16dd0f69878d4126a0d350b6f85afc16020c8105cf8cf7c60f62fdf0b8e8257446de0923134a838cc122a0cf10b5d87aec13e60bf3054585dac14360dcb05aa8213415521f6504a887a425fbf3337046e8286c3f3a09f31a004cf7e18b62faf05f985c741c36333692efc36542dba275f04f987bcc12b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf305cd527a611120d950f69838cc6d120b730fb987f2457420ba2bb74c5aec11121ed3056e83374a9d20e332e748cb22e5d316dd0f6d830ec11762fed0bd1573a619520db33c048a34412a554e98f6982dcc12e60ba31de88794ad1d31ed306ce82e74659227ed04f985e8c3db6383cb7b4c7b7413a61e6306b187cb2ced3085b2ab489422f6d33581068656da616e61722b5b4c327413e60d9ab9b4c362c524223f0b1b4c7b6c1385436985f585facbad309f30ff98cb2414b60adcaab4c27cc3de62288a2b4c322413a60b65070f823bce2d327b1048291ea482d3097b05a35f9a63dba16a70b33838b42d7a17e30f96599a619120b0f0687824148f52097b05a3859e43daa48690bfc83364170e17870fc382dec3ef60cfb068382a1c1c0e57a8a434c3224118e0cc7056382dec3ef60cfb06838281c2d0e57a9856483024135147a986c387d1c19b217f8b5d4c5b7418fa1f430bec9802413e60a2abed4c27b4141d5da9840085b743da60bb324d4879a4165e17d9071992fc4145549a98b6e87b4c81520bd90515838ac12560d2b04f982fcc3fe6080b0f7985d2c16560bdb0b5d82aac13b60a5b05a5838cc1bba1fdd0fc78b9c410020d950bc09c2a448820b151c6485c8ae1531f1d209485ba4138540a98400822241b2a16dd0f6985ff416f24e290bec828ac1c5609f305f985d2c10560b2b040d8346c17b616bb05558276c2e460e3306ee904a448820915065487ca42cb21ea12314504a611121f1d0be49b3c413854e298b6e831f4a7925a290fc7518a6119a168d0f86568a6100208893ee49ff243c921f1d06e4940a4138616e93c1482a84425e09091cd6835aaf05308010bc087bcc13e61e4b10b8540a613b60bf304a597d22ff9308010ba587d2c119609f305f987fcc3c960b6b0bf9884bc2f0209c110b854f262dba2ab10f6950f263fe60b5abee4c222419520b2904f69d7262e126c21066e5972610020d950b6e830ec1476163b0f1d827cc17e61ff3040587bcc2c96174b0415835ac10360d1b0f8d85a6c12b6173b0b5d8312c2d960d4b04958596c2fb20bd91f20879a4d092524939c49f924ee921fdd0fc797d24162a0915173885962be9308890f248372442e1774984448cb2419527348a3a4c25c42f020de913b85ad26fc92095d39a4c200411120d950b6e87b4c1c6632c90b8e82c54122a1f29059487c34145a414904ee859643d4208cd24c450526954216dcbf24c2004111208dd065487924425e178104e085b0410515a498400838c4146216c121b854926100208890b6e82a04106e0e010b4482e24646e093d06f4825c442e20b16b424c36543da61fd306b987dcc3e2a1715068a83374e7124788bbc4c5cc41a1a678991288e1c28f1316dd36c4824f4180608592ec45ce2610020889065882ac412121e36aec4c27b4b3116d89840085b7413ba16590f8087a8415426988acc4c7fc4d3130a2d05b652626111208950654963c4145a1eed0b8982db2dd1308010444836542dba1e691284824f411ba095b06ad82d6c3eb61f1d04f982fcc3fe60a0b0515879ac2ed60dcb04658302c17b20b550f248e6bc2f0208a1055082aa2fe1308010b6e830ec2c7609f30ff98256c1256093d0f3485f62d613088906ca85b74118617a3061d828ec2c761e3b04f982fcc3fe6080b040d825ac1c36092b0675822342fb20b550b3e837a4109a0bc904f25382611d60b552b04c7f24193966098444836542dba1ed3049e894243e8617a3061d878ec13e6080b0ba5833ac16aa1fb30f7288d4411b9780986ca87b4c11d6163b05aa85ecc2f4560098b6e87b4c12b616bb07198d4dc7ebe08eb063e87fcc125617d8adf8c5b74724270f0a5f8c27cc2d7573f1856185c742f462cf7199b5f7c62dba1ed312848f904f5e2093d046185e8c7ebe0c3b051d858ec13e60bf30ff98206c2d760e1b0495822341c6617d90b8e859f42f197af18f698256c16b609f30ff985dac187609bb1a9b8a2a42f456cf18bec82ae412560b390ff9825e42c760ba2ac78c2224fae248f1865483372e1e30d95051585dac3db60c3b0bec82d542f460cb904e155dc6463e0cdcb3b8c2dd42d794771851a820542d655b718b7d98dc2d6e335a10b6985f8c1bc66371973785af286e308a10bc05f5c610b60a5b0b2d827cc3fe6080b05ed824ac3c760bd905d182de42e4571718b308caeaa2e30b070fbd8799c625e3cdcaf38c7e14108a09c1040c5d9c610020d950fd49b2c4fb6243610f6187e942f4a0da50f378317c19be325f27d8891042e961f4b0465827cc17e61ff30515879ac2ed60c6b0bf98dcec16aa3def1cd785e029f630d950fce8d7bc10d60c6b04f982fcc1456176b06f982d5473126b913e285f6c6b56209f30f7985d2c10d679b11af78369419bd79b186ca89104c36254b105aa82394b96161b186ca82b9416aa08eb0ff9824ac3f4a17a50f378317c15d2373aad58c36542ed61edb061d82d542f4609c30fb2972c62f4a0c5eb658dab44a66270b11c64552c63ed60ceb2258c2fcc101609db0f1d8270c2f4570b186ca8216c18b6165b0f2d827cc17e6080b050585d2c13b61e3b0575891042f460b5505728270aa6630889049482a243f3a64312f188216c18b6165b04f982fcc10161ef304ed878ec2f4609c30b21879bc73126dd0af18c365411ba0c9d130e8b87417361f9b0bd1827cc2c860bf3040587bcc3cde0e2b0fb58376c73120b5504e1832e42fb164319c648216c2cb609f3040587bcc1396086b0f1d8d7bc17460cdf059182a7c71920c5b0b2d82fcc101609db0f1d85e8c138608b9058290744dba26ed10f375b7461b2a0a5b0b2d8796c3fe6080b0505824ac3c760aeb0bec85e8c19720b54a0e8ce6243cde6d513768c208c16460a9f34d089864108e173904bd8251ad5a343610ba187b0c2fde2baf34889e5443cde170531a88267419120d953b40827cc2e96086b122085b243e3a08dd0b2d8796c10160a0b0f1d82bac79ba0ba305aa82b2416461765054f9a6843d2a3060b1a8c24a43f3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7b05fd82c1cef1217d1056458316a88a0c88a062c38847f597f4586169dd14da8a6d8506865dd1618020b750bba835043f6a0b0d07138249c12f60b7b048382e9c70e22f813f345b51618021edd06868389c1a4e0b270b93825ec3ef60cfb0b7d8241c1b0e0a670bf387fec1bce1e471c388967c6b4217310f1c82b4c1b420903056c5c9163f4a0c4ea922c369411bd6245860087b747ca21e393622c346412322b60ba22c36741c65544587138349c12f61f7b048387fec159238712d2c54116486e0dceb022c7b7413a61e6304b18334adf0b0c7b2c3c53e16cb925058bbc2c7b4c10b60a5b0b2d827cc3fe6080b04ad832ec3c7639410f299f6163ce60ba2aec2c30b4e2f16d85871385c9c12f616fb0f3d8299c3c8e6984acc2db2e41c656985860087b74110a3e5130c2c78e42eb20b5914aa57a162dce63b906f353a16160a1ef8bb42c7b4c1c6616bb04dd827cc3fe60c3b05ad89744d93217a335d494f22f90b0909066282d52d90b0c8904838221c13520ac8b242c5a4c2eb2408504bd85b9c3ea60cd504ea830d499f1408586448241c178e0ac9054a83892ee0b08470b23825ec19f617e706f38d6843ea54b058f6e8274c157a1e6304b187ccc2c6e0c0f04b787fbc14be0cd30b82837941c3230730f3c943e2e20b1edd0b5e825fc4ca141058b6e8368c15fa17a2b702c211c188e097b05bd85b1c1b8e1e852abc56816fdf20a5b0b2d87fcc10160d4b0bc587c243d920e30b602c7b4c15ba0cdd044e8dc22c80b0c010f6e85cd43e6a0ddf06df85efc14fe0c410b9e85ebc2c860d9504e987fb43f4a090d071382c9c2e4e097b067d85bec1b0e17e706f38791c6b4216d3056985d8c10260de30bcf85acc18e208e50b228324c19d229d0b0fcc7f24611232c8bf7cc222415ba36c90be48352c1c621ff305c551be61b2a1725045287a7ad5f309bd06d152be6173a362ab97cc389c164e097b067d85f9c1bce76d8b67cc20b414614cf9920e83892e9f30bb31b44553e611120a3107189b8e42f925c20b47cc34a42ca26ad90684543e62dce1ee704bd82dec128e17473a6c53de63eba0b550fd983272cef308890f699d48412b60b5b263c827cc3fe6085b0465826ecbaf30add05ce83674699175798f8e82b72aaf30de5070c82d128af317091b6485ca43c91697984f6827c4c3b1717986ba83432a2f31fd10598585e618020c890508824443d2e085706cb85c141c320de51ae55e9e62ef62191253c5a9e612f62dcaa53cc7b743cf60afb04bd85bec2dce0d6725ec85b4a98f3095b05ad827cc3fe6085b04658a5b2b0f316dd057e8cc6290f308010b6e879a41ad20d0118905fee616520b54afdcc32ac155609f305f98316cf77167b98b61821ca8f7309a707165eee619ba0b9d25dc5aee63d921f08a5dcc337415ba0d9d196458ee612f60cfb0f3d8591c58116db986fe82ff412d975b98b618f0baab730bfb0ffd825ec3ef61e7b05338291c4b3d71b9968485b72a3730a230b3a87d32837309d304238291c12f61f7b0bf38209c6b424770a35cc7b4c13d61f1b0b4d8256c2d760a2d1ce4838cc1b3a4438ae5cd3ce442d96cb98b6e87b4c2f460ba305d987d0c13660add049e8296c1bfa1ff3379c582e63da60dd3056188db42f456f39865d8294a9e730c3b0f1d827cc1016165b066e83674173a32c8a59cc200411121ed306ce8abb41c6632c90be4826ec13e61ff3070585fcc51917939bd1c82b7442da085b052d82e8c13e61ff304ad85face8716e3984008222416221ec90bc087c841a117a39a81c8337410b60a5b0b2d827cc3fe6080b04ad85fac3c760ba33a1cce6c44381543985fe837f414d944398f69879cc18460a6d0f3687bc412e950398b6e87b4c1b3a0b9d21b489fb42fea1ff50bd182e8c17fa087d05d998b62d7b332a1040b52f6617c61fe331b854f662d7649e8b1ecc5b74edd209f3061d822ec2f460ba304a98794c3f7a0dfd316c567661b2a1ed30b5d8c1d42e2a0e32b0ecc5c24eb921e4b06a582e741b3a5d68bb6ccd68415a616d30bf19cb62f5b31ed306e994fa2d5b30ac10bc052b662cb63548b96cc7b746d3e31bcb16cc5b743da6093d29e48256c16e62eacba6cc7ce43f7154d9840b85acac9b31ed333b497964e6d209f33a2c838c4d93217a305d18230c15860b8d29e482dcc11b957598bba8374467014759846182b0c5c615b598f8e8abb2d6b308010b6e830ec2c7609f30ff987bcc12b6092b0bf5967a417b25199049e8216418061781055a88602e2b3262f0bd1545661a2608f2b0acc5e8c59ee084cbf2cc2a741c515e598400822243de6174b11449cda41c626a590518569662fa21730b52cca9bc3e223cd0b92cc256c13e60d8ab12cc7b4c1c6609c30b5d827cc3db54c599c708346ae8b30c3b0b1d827cc3fe61ef3049585f64b4920bd8b82cde024af3150598444836543c76261d0405833ac2cb6559905aa55e6611120d95047585e6c14b60b552b0482372e7331ed30719822241b2a1ed30bb982dcc16aa2e1d2accc7f2411b965998400822243d921671071885e0415a209a0a8ccc30ec2c7609f30ff987bcc125617eb320c5da6611120d950b6e87b4c2f460ba3063e9aea42fb20b730bb9824ac11ba1ff327045b2662dba0a2b061d9526617b217fd05d1512661b2a1ed306e985f4caa3217a3061d828ec2c7609f305f987fcc3de6174b0415835ac10360d1b0f8d85a6c12b6173b0b5d85b2c125628b10bec82f64cc120b9535a4554661b2a16dd0f6987d0c2f660bb3049e8256c1ab60b5b0fad827cc17e61ff3050582b2c1456176b05b58232c181617d905ec8a2c4a4337e4905aa588663da654b13c0c8270c6a6e0c230f6d9506697e20e32b20ccdaecc0320bd8bc0cc5b74127a7f0904ad85e8c13e66368b00cc20042dba0be90b3e888c42f014fe9864482f44132a0ac90ff2828d2f7d368e9066e56fa618b644b10b2d52fa617e609db04e154fa611120d950f6982ecc3f6617a30f1d89fb410160ceb0b2d923c416a959e9b8b882002d3d3) (ReplayFast.packedGroup 6 0x16bd060985acaf81b6c75045c8f82494ea0b8f0707824dc2d1e084f0b878204c191e0c01064485e3c2e2e170f0f879e3d42ee20cad34ca83504dbea097b048382b2470e20a95040487b44d90a1e9d2bf282372dbeb1e8704e382d9c3ece16e7299a8324ccd6a0c8904e987974e9ea358110208599c3cce0b7b0fbd87bec190e0c6705838205c159216b3054a820243da217e504d482d1418ba08250bba85e82e9eb08a30b69924542de61fc2bc7ac32b4b1eb1edd04e9915d412f61e8704e38369c3f4e16e7299a85a4c192673750b5e9b5d43cce1f450fbd85f94a9b173758f2e8210c2f6a16d3045685bcc2d396d758f6e85af4153209670fda962d28aeb1e5d05538299ccfca0e2d1ac087b9c53ae0b7b04c38371c174e08670f9685ed43f6a169d054c85f943e896a75840d8223294eb0a2b0495827cc3fe6095b0b5d858ec4a616c7585c7824dc3e1e0e0f064785a3c1912084f0bc785c5c1a1e170f040983794f56a1e93064985a4c916a097b0fe38369c3f4e0b670b7399ad4fb6a1f7b05838205ca9697db58f6e8274c3cba1ea70f33838b42d7a3581044c85ed4679608fd063985a72a36b1edd0fa298e54113216bd0f3387dec102e35a13c5a59ad6186a67890b695ead6e56a0c3504698d2242dcd72b5864494cd42dce09e704bd87dec120e17e70413952d6159235a1054a9e2d63e0a0a34ac5ac33ec8f721f2ca45ac7b7413a60a670bf399f942d7a35810b5987b9c11320dc30bda8c4728e6b1edd04e98299c2fce16bd04c985acaa66b08d306698d684d7b23580ae9ac364410516d358444836543da6250939b4958d411ba1fc9044e87c74b1aa768505d185dcc18460b552df887dacd3d27698ab1ac25741b3a080106ca85b743da676850f729126419fa6c9904f987bcc1a161e8b0ba5826ac10d60d6b0b5d8abc4155a099d0b5687ab4d5aa0ba30bd18208c2ffa0e230ba182b0c13660bd90715824ac17e61ff30b6585eac11d67809050a82254118a0dc50642996642c8a08290674827a41a22178107108268414a25ed50fbb91b52bdab0c010644829041222179738b48365a8dab0bcf22b4825fc96a96ad5851d858ec3c760bf30ff98202c2d96092b067585f6417b20d950f69838cc3dca5218ac6ac222412ba1fc9044e87c749f0960d58b6e87b4c14566c990bec831f4b6aa0dd30bb982dccdd126218adaac7b4caa320e32a5aac20042dba1ed30f798342c1356086b04ad8e724f0aa08dd0f4e82dcc1c6655190656827b4155a16ad0f5685ecc13667809067e85ff41c460a15044a82f64118a0dc507158321417e665990bd5820a42c8a0d110b60833a42f020e2104d082944ccd17855844483654c3f21ed2a42ac22246d120ca93c0458156100216dd23ca879a412d208cf041783764cf2b56e53eca51e56882a6a94bdcac36543da617d304198223c194a7194b1cac5d543f8a1744becac7b4c1456092b04f987fcc14b6163b056e83374e9f217a2b4cac2bec78a27a78b8cac5b746a6e176b0475833ac13e61ff304058256cc012092b0f1d9526412795a95851182e8ad52b0d952a4a96254111e0ca51a9b85dac11d609f30ff987bcc98c9549586ca8363c7c820ca51284562561b2a1ed32f8a832944a120add066e9eb64c6c95f1586ca85b74b9720ba30bd19145410b60a5b1284827cc3fe60b250f8d85a6c12b616bb049590794d7ca0a2d049e82e74a87145158f6982b7419ba0bb315765245618020c890f6e9e9e419a616d306a085a4c19aa09d5041a8d684483a0817060b87dec2df61e670b8385af4159217b5047e8202419d2094506ec87a641849441584448365415121e8904c496d94194a0b252b72972e4174617a335f282b74afcb1f1d0f4759f9614ce17e71ac08d982b7cb0b7b05d35af96100216dd042d8316c76e209f305f98592c3e36169b04ad85aec3f960a2d20f2824f474820dfd05fe828043fe2096ca0f2c5b743da609dd0fa194b941c6576e5aa0c8216aadcb0a2b0495827cc3fe616bb052d858ecd80a0ba2a972c7b4cb9727d85040085b74b9720d9d05d185e8c19ba0d23063e8216c14b609f30ff9820ac3e36092b051683764aee20aa10b2c5dd962dba62d9049e82e8c7c22095aadb2c7b4c4a120add066e82274c6cb53d93b42827cc16e63b40b6b2c5b743da60a3d0b1e87e8c10c60c6305318598c18660a33051b85fdc101e1f2f059f831fc17fe1fff06ee87f7417a61fd3213299292d4cb0d9505ca9972417465da90bd150996a94a4ca50fc799094c0c94c6584008352c12561f090b8485f6417b209c13d485219611121e4b042d88822c0cb0d95275290e944882174b3152827cc3c960a2b0f3585dac187670f10f8485f6416aa29813ac850e96100259a50ff985fcc1a96092b0f8485c2417b208713d485669611120d9504758296c2c760add05d185e8c3f925da905aa53a96111239890f7985fcc13e61ff3042d8232c15ba1e490f8e82dfac54b174b04f9828ac2fb27fc905ec532961b2a0ca50fc75529613da1f8eb252c79bcd14a1f8ebc52c30044ec21edcb452c3654c24a09250b928229419be0c5f04f699094b64a164304ce82bfc195a0885361256c9619ba085b04f985d2c2d3624410b648204c110a5524b692c28d4192617e50b59554962c861fed053695dc4f4f22c09043a87dc4c90a282ab092d60943f4a08850b21827b4c84a6a24bb12c5fb4185a0d751eea97614db0a6d44b512c22243c92174b04f98216c19ba542506569b0963fda28af3fa25d0962e420974aa12c267415fd642585ce82bc4aee178259c3082002b04b088906ca82a24110a0cad04f692f1417aa3871048382c1c12f61f7b042385dec3cce39c1312297b12978b16430fd287fb4515e0b7f3fa287c7415fe216d04ce9d9c4ed020ba32bb8827cc164609f106b582252a38b08010b8487fd42d427ea0af62c967c3c7269850bf782a7c3d320cdf0572827c41b8a0e1517b082d52a58b1643065b58b1618021f050f9885cc43f221ed106a05d3161912358105338799c12f6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x889067a831d4111a0c6d0bd6990943c921ec906e487e341b9d6d3d86ca87fd42fea0ba30f5187e54d279793d8444834a43ea1693d8f69831b411e60e33056182ed2827b16dd251e99de419ba1ff50bfa87a8c10fa483ca31ec20042dba1e35049a837d2947b0d950b6e87b4ccef21ff50bfa82e8c3d460c05043e920f415ba4c9d06c682ecc97d2094aa41ec200410b60c5b052d827cc17e61ff30f7987bac1a961f0928e28370417697bdd8bf587fac3fe6080b39eec296c169664dcb1eec22243e3a1ec906265777610021741066082132ebbb0b071e6e87dec3cce39c0bceed67a495b959dd842385dec3cce39c112cf5477611120d9514e787d9419560aab04f982fcc2e96094b0fb587924ff721708b56ec7fb474dd4add8fe69cb761306749ca96ec30ec2c761e3b04f987fcc1016174b06a58596cc9bb4c9d066e51376193a1f5cbc6ec78e4f14a0938b46ec31c4b38148dd91a882222e1bb0801044485b743d0217e10ff0824f4e4b20c30bbaec5b742d7e3e411a68824f2f6bb08e30b2956d762e9609f305458362c10b60e31066e82b741722171d1576535761bda6778baaed79c41001555d84f987fcc3de6795d9cc493192b2bb0d95044787ea456826c5d04238591c12f60cfb0bf38379cecbb35a10ff68be442da62cf306f191cd2d4bb09d33b8282f8c2d661695051a8791414495c5d8ff69fa72d8bb0d95049c8835c3c72459d06748287c3d320b590bac8267c100a3f2104528d4dc3ede176b0fb5827cc17e64d9d05558330c2d715b9d860087b74120e0b0704bd87dec108e177b0f339861412714d9d8b6e8256c64c23fc1049e516763dba09390f1c8b0242e321759159054676d4f20906b0cec36542e4a088ebf4eda65458125e8504238b3cc12f60c930b499a834cfc95a9d8f6998a741ba66cb929f4885b2c53b1ed331ec8be24e5d277852a0c532768af20888ba4ec5b64a93b0889302a82bb4913a164904679ee52913b7da92a4a97834f63a0b8f044483654194a25491284994343c9264ed36b65ec761b2a410d21768249418aa0ca50f9282c943d1e2a2f0bc7824dc109e168f064785c5c3e1e170f04c7832b41802081306169a654b83a177105b8835042eea0dd138669d7343faa1f0506988314413f60dfb04bd82dec3dce67e4ae0edefb4cfca533504bd85a4c17f609c70fe38389cc03a1fd51c388a684b599601daff6963d41bca51b4aff6c2f943e8a0ce93cf68343c10a21f050f985efb63dba16e70f738379c12f60b7b067d82a9c14ce0ba70593838b46b021f2d068685ed4cee179ed8400929d453021ec31d108376418760a3b04f982fcc3de60b2b055582ce41b720d99054885e02b5db16dd14c487b4a95db1edd04e98790c16863550a176c22244a127d8d3286879241252536d38c6593b61b2a16dd0f69890dca1da7df106e99c132a1db08010b6e82774d93209f30f798206c111a6c6d06ca82574e55a76850f8a9eeb418460ba2a9b6d32b4117e64d9121b941b42d1d6d6d8400822242dba666d046e821742e520ca93b4290a34fe1a78090bec82f6412121ff304e085fcc14960b5b23a4599b61b2a16dd04ae9cab4ed0a261d0f8a82e8c2f46428d310c831f42fb16c6d846e8da2490aa0ac30ff99c564125617d905ec85b0410b21780a836c36542dba4dad04ae9cab4ed0a1f1535849eeb417460c2320265eeb62dba0c3b0b1d9fc2413e61ff30611831ec125608f3040182f629b5b080104448237410ba172906549da14fbe27f0d05619e024d93209090bd187fcc13e60a3b04958206c17e617d9044685a2c13821e9138ac5cab61b2a1ed306e982ecc3f666a6515d085e8a995b0c0106448274c3e0a438d2c968359416ca09570b3b878fc2e7e792d0b26830b4a31a0e1f0fe89b4b43e8e08c704bd82dec17f60e2706bd8599c16621f9106a085dd4f6d16d2d85fc93a1410461e9905d1898c417b1792d9baf820fab25b20eb3896830b4a259712da096944b66ebe09ed04c7504b63dba09d30b2694634959a69cd06ba948b412860d43064f87f443d9a24c90453548b63dba09d33ee694f343cc60b63059e824cc2d3e1fd106448228cc49a1731056485fec3ff608510ff282dec3ef6098706e38239c1a4e0bc3050691e343f6a16990bd282dc42e8953cdb86682144eb9a1f30bee6c303c136e1fd10b989d73617f61ffb04bd87dec14ce0d273db45a736b19a6f8d064498934159208510f9882fec3ff6097b0fbd879ec14ce0d2727c696b366b027745068652b3619120c35046a82f5414d260cd27c69be3415920b070fbd85dec3cce68cd2c66c27b42f1d68cdb8668d604ee8970cdb0629d3141a1960cd864487b7413a60d7522a682b24c18a090706838283412f60b7b0fda85b9c118e724d06e893534e91a1e6304b18234a9a9b1edd04e98250c16862ac8a2a6c3004191209b106d885ec417ee0c0f25268d60414ce166704bd82dec1b4e17a70676823b41aa61e9d1c5885cb2949b72f906865c93618022881064458936120e4c4d04bd87e4417f61f30a626c3004120e0b0704bd87dec17f6177b0b98837441a81704d8f8a82174d612404d849e9ba245462095ab7c6c27b4126d4f8d84f68213aef1b0bd906f4827a44721478d864482fec2ff6097b05bd8241c2e8e2d21056450e3613da1e8ebec6c7b4c94ea2af10bec827cc3dd20c3b364c82e8c2f4629810b6192232e31b09ed0687546361b2a0b153d469da14d6120d2305d1830ecfe1209f305cc96762f51b1ed306e99e024fbe21ff305cc824ac17b1428d8515824ac13e61ff3242a9c162e91b0bd51c38829a4160e1f7b0f338d604e581488da9e485dccb7e1508d8f4f87ba42dd22390bf86c36543c96094b06a582d2c13e60bf30ff98202c3de6095b0fe5825ac11d6163b3c04834ac16aa0ba30bec8e6bc61763a40b286c5d2c199609f30505830ec17760ba3306a85e8ac21b1f053f065043613da0e0ebf06c21443f715e0d844483654151216c9369a82494194a1f2505929f032d41b1edd04e98299c2fce) (ReplayFast.packedGroup 6 0xdcf0b8e889b42e460a2d2ec956e4ec1720dceb5c9c2d1c2e8e097b05bd879ec14ce0c4731225764e11120c750b3685fd413ea0af12e4182824c2260bb4b4c9c32241b2a1ed325898208c86260e330f599a84c2c9e44930b528794c12a609130471826cc2e9e17a304d2820141c0a094f0b70879643e12365d3aee8dfb412e1449386ca9c914c12608a50b9282d3cb8ba174eb049c22241b2a0dcf0561982e42e3a0e05052a85b8410e61f090b8495704ce794b1386ca9778c17460e050b7050c4e3da61e7304918348c2f9e097504a79c9141ada09f10ba7830b43fa25b9d2adc92d0ac2271e49046682a3410515e138f6987fe41a0a170505d185e8c129e164f0b618aed2d4270d9506029d6e2e4270d950f698374c3ce60ba30f518301413854c138f6987bcc2fe609f30ff98216c187609bb056e833743d460bb33a225004e15ba5b59066e57f8e19121ed304e985d2c10d616bb0719859cc2d660815051a87a54192a0ac90ba785b24e0815de386ca9ef0c124a1e550bca83154194a16a5045285c94c8c60add066e97b8c16065462bf71c5c7464d95ee3ab7192be41b3a269506bf55b8eb5c64af906ce89a543f5d5ae3a97192be41b3a269505e754b8eb9c64af906ce89a5419ad5ce3aa719b38e95f20d9d134a85f7aa9c70885060087b7411ea5c6333b185cd43e6a0dbf2e5c8e3241b460abf228a830b42d9260c5070659d8e96c60adf052f97a143fda6044a5b1d4d8c3d7e6362a9b1db10cc6c708890b6e87b4cb9727bb9257c8367417460da304f989a54176609bd228a8792c2dd60cdb06c183724136a0c3d067e834243de24b39067487fb47ca208470b23825ec19f60a670bf38379ce2095c63a57c836744d2a1f76ba31c27ccf7715463a79c82e8ac8c716dd042d8316c14b6165b04f982fcc3fe6080b0ba582cac2d56081b068d87c6c2d36095b0b5d831ec2d9617eb0b6d878ec17460da30581826f4eb46083d231e8360aeb4708010b6e9928c2cd2096906b48325c2e6e0ccf0f67830bc125e172f062785d3c169e1f7904a7832543cb20d052d51c274c8b3a5b9d04238291c70e2097b0fbd82f1c2fce08271ad09b494d4b964a3860085b743dba093d0b7e87bf413fa77c33a919f88c2ed20a970f9b85b3c1c5e0a4f0fe78f944110a0c2d04238291c12f61f7b048387fec70e22e110b98899c41a9d75238f6e8274c12860b430b3789c2411be0d7f0f6182b0c4c3259d9064f5f88e11121ed3065693f0c1c663a5505d985b0c1a724d9d241187924145a096d0704820a41a221f7730bc9508c3fda3ff6aa11c7ebc110a17df3411825fcc9f968238ff692c1290470af105ce835b2a04708010444953e4d9f20e31347c879229f870d9d2c3c5df0e133a1f4d2c3c8dab43e197bc3a96e9d5f4b40663c30b348273cad0563c386ca9d50c16060ba30f5187fe4100a0a05070287e54d386164337015a70ec58651c31c649b00aa38716350bab835dc13be1ebf05df821fc175e091f1ce087cfc14ce1e67183d825ec3ef64403065f58b0e100216dd042d8296c13e61ff30f458206c1a36095b063d8352c2e125c8339a1858d4126a0d350bab835dc13be1ebf05df821fc175e091f06668e70498060cbea5a1ce1c42e61734384009b00ca5061f0d066682b342d421f9d3f7e5d50e17265543bca18333c13be5682bca1c20042dba6e830b6c82214e88616350f1a834d43c7a175706bb87afc177e087f05808320417ba083d0fd29b10c14b61ff30b6d8360ca6061ea2b621dbe0c71920cbeba21c5b74ad060c970b9b87b3c185e092f0b9785f74187a724527c18e3242f9e6f83be019b0929f070c8906ca8216c14b609f30ff985d2c1a9616db0b848360c17461ea3040283014129e164f1db98f374645e387117088373c2f9e68fd2b9e859cc2d92352120dc5fa0e19e216f13f7e5ba0edc06408305d795a0ed80638c9052d87fcc1a961709057887bc4fdf952838b6e8230cd1fa386d049e5720e10021f213c9e5320e100216dd05d18368c137a292b0f6182b0c41d209fd0f9096764f27940838400836542dba0a053c7e8368c3c6a0d35058083204a6055b03865f8267471924c590fa654c0e111261d905789840c10b60c5b052d827cc17e61ff31a008386c1a961f0906e487b243f1a1f3eb081deee48a2a09f30f258db22dc07080106ca85b743cd209690627828143db15a038515824ac1a5609f30ff98202c2e9673dcbe01c7e94110a7624b601de3f490054c0385338799c12f61f7b2201c2fec160e387117085a00e3d860da2a401c3654195a697930ec82bc43de27efd056e83374f7720d9d04f989a543c9636c9228a87a8c1b460b030ffc820142fbe097f26fe5b7f676e60b30a6fec7ddc19ae0bcf045f87ebc3dba09d3357e8250c16865245046f89864193d7efd84008222410b60a5b04f987fcc3de6174b06a58a5c42f016afd856e83374f7720d9d04f989a543c9636c9228a87a8c1606177f327ec59fc3f4a6c24bc7edf5f4a1fa4c78b47ec7b4c60f60ac33b72543f61b2a0a053ebe8942412b60b5b04f987fcc3c9608cb264e51df614d2097b0fbd95d6496fb1e7b0ffd835042f221f30a1bece5043ca57d7d86ca85b64140a25d12a4e5d5f610026c7d0ba58232c13e61ff30f2585bac17d6085b243285fcc3e121709231e82b7419ba4a7d33bc87fd42fea0dc10b5085e0294fb08010b6e834042fba47bd06fa8f6b417696c7d840085b74f7ba463d209e859a4192e1737066787b3c185e092f0b97834042fba4ebd33de923729f7b4bf1042d5def61b2a0a05396e59ef6f77a47bd8fd698762f77b08890f69837d4937a4c9d0f848216c18b61ec906e4827cc17e616bb0f7582ed41b3a099d071982b0c5da149bd84a58352c17e61ff30f758296c15ba1f1d05da53af619ba75c9042d8316c14b609f305f987fcc10361f1b0b4d85aec18f61eeb070d8352c3e126d3d05818260c189e7245239e82214ae7a0c7105a7828b410266979053685d3c1426770522ce55cf61112673d8578879228e7b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x596b9db9945e2d2d716dd06e7946ac13ba7e6b0f47505ae5c220b1ebf35db9acdc5638c8b735d1eacb0d65cb905d185e8c3e864a6b042d827cc8d714a6b8f6982b7419ba4ef305b99b0143d7609bb05f987fcc2fb617f30b918590ca015586b8fd783654cc160ca527a5827cc3fe6176b042d830ec13760add05d19682ce73147ab8f699e4e4f04a1ef306f985fcc18164c1304f982fcc3fe60a0b042d830ec2fb609bb0fad833742f465aed2db4526ae10b661a13559546aeed566eab04f987bcccbe61e8eb755c216c187656aabb55c5f7ccd5556aba35582b72cd574aab3f9551aae3da617a305d182eccbe554aab8b6e8216c14b6165b04f987fcc10161ef304ad85fac3c76093d05d182ff41afe097f0f47902ac2c8660ab8ff699d2a815778250bfa5fcaef7d20adcaf95d89643da60dd305b996fa419b9672b8444832a416520d6cad95c30ec3c7609f3040592b62a65716dd0bd182e8c73925aed36dc85c8a9a570d950b529872aaa5716dd23ac87b4a8a5716dd0f698216c2cb609f304058256c2d761e3b0bd191d6417456e2b842d8596c13e6080b04ad85aec3c7639c8ad15c335c2efe1f77045f908aaa45708cb3115d0f244ba1422b86ca8235c16fe1f3f06e787ebc17be17770f3f828148b965fcb06e682f34ad96167f053498314fa155fcbb2e587a3c9e961ff3052d826ec9b961eb31c64859fc185a7d0b071382c9c9696097b067d8379ccfc94dcb8f69838cc1b3a362ab2e5dc72c1b2945cb86ca8249417aa56cb28e59c72e3f521e8ea8e5d7b2c3d1d61cbb14e96a74f5b22ed4af65c36942f4a0b5f3e6587e7aad970c0106e682f342cfe5acbbe8595d641c4e0d273062825ec3ef64b7cbe65d982c13e61e4b0bb593d2c3fe608cb04dd9a32c13da68dcb465c22241b2a1ed30f248245416aa0ce50719836745c394f4b8bf982d6cf415574b8b7299ee2ce9716d904428335c179e1f7739a552d2e2fc638bcb9a5c5dfc17261fa5045f9f52e1b2a760b14578235c16fe1f3f06e782f7c2eee1e7f05e687a3c3f5209ed06ca9e42cd4960805060282c7c2dde322f2045828b4719238e10f8d5a92e2dba1ed32ac595e2c1ba60bb30bd190414d216292b058f85ef47192085b3025827cc2dde1f1b1917828b48115604b842d8316c13e60bf3059582aac16726a12abc5c22242dba4ef305448267471924c79042d8bebc13e6081b0b5d8cb243e1a39c9049188ef2ab171ed3056e8216c18b609f305f982cac2d56081b0f8d8256c2d761fbb0f86828b47392408b049c878e43d32748b3e45838cc5f5e092306ce8330c45c97c8b86ca85b942d8630ed123b5d22e18020d950b77834e4645e0919058f835047b820e1505ac82d7a811708470b238b3cc12f60cfb050985f9c1bce099d3b2e95dc413e20b5ea585c30b4fa160e27069391df4c1897d0b860087b74161a0d0d0fda85ed416ea17751d905e42e3c762b51198e5a42e16460da3061d827cc10360d1b196487c343f3a175105665d82e2cfe7c032f395982e3de6095b3d05c97448be55a0b86ca83294f1fa7ad91cc48a6444ba1420b8b6e87b4c10b6165b04f98202c12b616bb2cec878ec1c6609fd06919abe41279500b84f687b4c19ba0d9d071985aec13e60c3b05d185e8c16462eb10461997cc2db20d7f06568335c12fe177f0bef9718c179e1fa5045f985cacbe71faf22f9ce624a93979f384f6933ccf5e62aed0f698337410b65cb904f98368c2d762bb4a779db3cc193a0cdd05cd82fcc18b57af3844485b743f9217c92e5c97ee41b720da314d885ef45d616cf3b5b48da2299e7088906ca87b4c19861ec317589778c9ce61795058a838542e2a32c9071994f244fda09f305dd8a6c41756085b05058220c19ba0ccb0f24832b471920cd704bf995cc1afe557336719a5caaae70c0f3cb9595ce1b4a1fa50f575e5ced9c6177f38b95a5ce1afe5c6338b9c2f3cc80a61738ff687ebc110a5e73b56e9fd142cfd4e738b6e9decca4e60cdd263c8216c7c12093d04f99be14b8e55273be3982e8c1b3a27ecbe39c3674b8e708010b6e87b4c1c6653c90f5d836ec3dfa09fd05f98202c13161eab058d829ec18360af93be18248411a177b3844485b743da60a8932d9827cc10b60c3b066e8a6c41152085d071994f243d7609fd05f987aac15f165b38b6e87b4c12b616bb063d8da24127a0e33066e961e47c117eb38f698216c2cb609f3040585aec3c76625307195eace1b067463066d5aace10b60a5b0b2d827cc3fe6080b0f798352c2f16248928115d2ce100216dd05c0879a412d20d6905b48325c2e5e0d01044085f74187a164329a995ccc110a5332ab99c3654124a09a505d285d3c169e704104729c702a6670d950f698274cada60dd30f599a84c2c9e723304028253c79ba26dd19178e1c4108e0a4704bd87dec2fce08270b598d6849fd20995111a896cc12620a3504ac85ee45841723386ca9ef4c2f2a08a50b9282d3c2e9e0de5070c8322410626b9328b89c94c70e2094f1ee085de414a208d1049482b2410a2610d0f9c8251c12f60bfb04985ef4e106259d339e98e9541b9d73d386519f74c2e46542106e75f74e1646088d06e7822242e3a2ed10bc687a443dea6bb8ace9c5b84bbc61f0906518373c2e3a76d30591822345da263dd0f485db4eaa421722ab69c7b4c1c6616733ba98365485a6080506028253cd8a6164ea169dc34c2c9e74d306d187b0c1b9d74d386ca87b4c3ce61773069187b1416aa4e5304a75c34ea2e238713fa98348cbea57f53b7a997d4ee8a6094eb7a9c36542e2a1f78bba9c36543caa1795045285c94169e174f39298eed4129d535386ca87b4cbc2669932829838cc2ce6625304a79c914f4a60d950f699714c2c9e0c0514c082e8ce42617730f6282d549ca7174f0fb2832543cb25aa305a75e94e114a172505a785d3ce4a70c950f2c96a8ac4a70d9504028348c17455c5384a79b14ea2e238713a29cc8bc108e0a4720dc825ec3ef60cd50bf38209cbfc5505386ca87b4c1ba608312dc98201414aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa8ada3ca6b43de56b47842888a843e61734785ec85f6415d2508ca1a3c5f34e30e37acaea3c2d542dca6546a6a3c2c14b28e31a117085951e3dd20cb917588268ab28f0c8904838f682928f0d9530a39451e3f520e0eb0a3df91c1c1d4147bd2383652fc8f4d872e755791e10e21e48b723c365415d21f650bec828ac67a20e2abd23c385413323c30b523c30b4e48d4a4784f69f01ae48f08890707827b4f80e0a4f044287e94179e3e511bf9997ec108e0a470f238284c10b60c5b04bd87dec2df609f305f98241c144e1ffb0b9385d2c10361f1b070d8e1c43e6229510446828b41a220cb532128e3bc3f194d878be682f3aeb0f095b05ad827cc3fe6085b0465826ecc80d498786169461ae30f552b0bd15461e18020d950f6e9cdec2c6a17350f9a822d416ae09770f6787b7c137e0c7f2c0385a3c13da76070be6830341c4e09270593825ec16f60cfb0bf382e9c1bce35a1270385ebc140a0ca53d838974412b61f5b04f98282c3c960c0b1cc496c1af60f4d072d1556c1e13a61f090b8487ec413e21f2d06af8378c1b4a72fb0b595341e1b2a09d306ea82c143e0a16d305698347c15de081306f185e7c2d661f65064998bec1abd4e0784429181aec0f6a07207587fe48c0f0c0d39fd829a4c1896a0786068389c12f609071c389afecf80f0d9512e883294f1fa1f5b18c88e622c80f08890f69975e498f1580786ca836a41aaa28b10ba58232c199609f30ff98282c18760b5b05dd96fec87f67bfb8be6822fab7f725d135fdc5ebc110a73fb85068249cb7ca5beaa1fdcdeb42f46552b045f5b7ee19ba0d9d29955d7ee17f63d212e7d597ee95f233aca2fdc22243c960d4b04f987fcc2e960a5b30fddd5e43c9141fb8fd7826bc18de1eaf0be69a5e2edf71fcd04c1826bc3cde0c4f063793572d5f71fcd06709def2e5f70af3064982b4ac5f70d9504cc838544c215cfb8f6e82fec3ff60c0704bd87dec2df617e704f39adc2d1f716dd05af8235c16fe0dcf0fd787e7c13e217090f2582d2c13e6080b0f798256c1a56373b115d8b472e6f746eb071382c9c12f60cfb048385f9c1bce38711ad095bac1baa797ba26d85b4ab2f7088906ca939ec2e2a0b150f248232cc54a1ff30bf98e6229cf76d3b2aae959eeae76179b052d91372f4f7080106ca9beecc8f609f304f587c6c2d360a2d36ad825d496760ca10f8a95aeac8f7088906ca8366c10b66d3b0fae87c54162a1f29064e98aec2e465abab7ddc20041b2a16dd0f69830f413ba40bb04f982a2c10961e4b0be5832ac17560d9b042d9b4ec2e120b090fae82e54162a09150fa0832741b660bb304c8825c4b57678bb06fe82ff417e61e9b339555aee13961f1b0b4d85cec90815abb8f698216c18761f5d05d98268ac57717db0fed820ec17e61ff304058226c13361f3b05e592102f1770df30b95836ac73120b390542826e4eab940bb8b6e87c6c2d360a2d36ad87ff43cd9573b86ca87b4c11d60a5b05aa87ecc3eb94b3b84009b4ec13e609cb04f5825d41942246cb69dc36543da6176b06cd8216c9ef1453b9bd787b4af2770d95054787ea43fda7d5b251d87fe4140a0e0505519fd6c175e5de30b708222c3fe60a5b056e87c74e6954a3b86ca950ec124a0ca5045285c94175e0b9f04af82214fd39543bb81d9e0ec17267ab2bc1dc296c3fe616db05c98360ae07708890b6c9576c3ec25de3065196814111234010f24827cc3e965b5d06c58212c3c96085b05f9828c43e1238c904c585b441af251dd04b85576ea3b6340104f98216c15ba0cdd06ce89a543e7d51dbbf6d82b743e3a1f3ebf6dc216c18b609f305f98346c2d3616bb0b458386ce1b60e27069382c9c12f61f7b067d8241c3ff60de71c389e36c1baa67e5226dc378c969578dba1159d56c3e3a16910fc65c36e8dd60cbf0f9f9356ca8417f5b86ca87fe4180a0a05070285a8c15460baf2ef185b843e160bf30b458386c3d22084d39a55f56e95f235af36adc2e7494b54d5b85619716aeab7595b0bc687e341946495b2d815656efdc61f1d352d5256e19120d11165887a42c2b71ec317b68216c18b609f305f985a6c1c36084d0bc685a44fdc66a5b9a009296e15e2166cb92dc5dac15d609f305058796cf7715c5b8f698bebc1c660ca30bce87d32c8b70d1507195116e15d21784bc2dc5b0c2dca09b8b42dcc6bc1b29485b8bf98302cd6b21ff30505923aaff370c8f05c79be6e109e178f29cd87f5470e20b070fbd8799c3d1e2a2f1ac098baaa7371e8f22958a8bc131e0c2d064487b4c13a608a3328d8210c6b020a670f338359c12f61f7b0b7d82fec3ece0a1705838205c15f635a1368d8343c2f86298129f5830ec12520b9d04f982b2411ba16bb058e85c741c6616730b598378c182a0a72ac4dc24941baa0da50fd285e943e1e090f0b879d274ba360d0f0f478a8bc131e0c2d31269946c6b020a6706b3825ec2df60bfb057d9b3aaba37751b0f475b46e3e0a6ceaa68dc2c145c21751bb4f587e648bd5651bbd758383c2e2e0c8f04279846a923717a330ac8ced41875611b8400822241b2a16dd0b478243cc5d6749d0f8282c141a1e0b0f10648a6043d8653eb058a830ec14760a8904f982fcc139616ab040d8256c1c361fbb0446977742f020d21049082c8415520af93f718da241c46178d0b72824f414fa0872adf5c3224770260c506148c342a7d7088917988a6043d861e49061d87c742d2209f3353a9c5628bd74a75057498d84e3d569eba53a82ba413b171eb84008365453021ec3057487d9465220a3b0ba089d42add70c01061696b2a8dd70c2d3e855ebae191e0e0f0b8b8213c110a168f3175c3004126e4b0b04c7573ae13da40eab675c32243e6262c51f96553ae14ce1e47060087b743c726c45049c523ae13761f5b2875c5e8caa560ba2a075dbdac8a5660b920095bdae9a56696b1064955ac1afe586b0b6c98dac110a0cd705e7822fc86d5636bb2b58322286d7097f0bef87e942c86177f0ff69f52aaad778253c9c595ae2e92456b8fa494b14c155) (ReplayFast.packedGroup 6 0xde70b598378ccfc97bf78600838841a821fb53acb821d42cda0a6d0bf88284c61ae1f0ea6fbd082c1a466802aafbde7dc100165f78400997ecf3ef085b062d8296cceee09f305f987fcc1402174b04f58206c3e36169b04ad85aec18f616cb070d8352c145a5cf70b8e82b0c426e54210446573de1002088906ca85b743da65757313b838cc15e21e490f8e8324410e20829062a82e543e1258790660824f4137a0a4cb3bbc20043da6085b062d8596c935609f305f98202c3de61f1b0b4d8256c2d76168b070d87eec3c76178105169b9dc1c6657570f78859b4aee217210f399778adcef0d950b6e85c7415864105049e82ef41b7a30ed05269985c3dca1e90b13bc5b74e372166d049e825d4137a2faeba3bc200411120cb10558824043e021e370ff694edc15ba0cdd0b8e822141b2a1ed306ce838cc2d7609f30f2582c242e4a08a50bdb9fa741b6d53b786ca85b7418b60a5b05f987fcc3f960aab04458352c1a120b090b70831542e4a08a50bdb836dcfd3a1705055b87b0c11220db90bde83062cd6f749722959975c15ba0cdd0f8e85c74fc2e68b70ff69165c3c6e08890f2496cac6d1208a90bd1827cc171a25c8b45bc20041b2a16dd207582404aaae0c55045285c943fda0db70bdb9165cfd3a0d050b8287adc156e29b1106887b0c11220a3b248d82fcc2cfa1fcb060c554de1b2a16a5230b514de4b5e166cbc9bc36542d4a0bed0f849185c656e1e4ab09bc389c2e4e097b0b7d879ec14ce5636bb1bd8b1c1b2956378f238967acc6f0d95069282f12f46f09ed2e5c568de1c4e172704bd85bec3cf654eab11bc389c164e097b067d85f9c1bce35a13cbd550de11120d9505d485ea43f5208550b2a9d75c3c6e1e490ba587d2c199609f305f98282c18760a7b05dd8221497ae1fed39a552f5ea7ae6f8304c754f5e3da64721065182b0c655a0e330bce961e2ebaf1e3731f387a3acbaf174b04658332c13e61ff30505830ec16b60bbb28755075e11121ed304328319414ca1e57046782b3c2dbe163f049f834fc195a088515a087e942c860d95173083654f7ce165f30ce82d5415d60a0b0f2d9835c19ba099d361287f7ac1af09ed04475035e11121697045b87922deaf171d05618cf5415b957578f698abb41b3a1f1d071993ef415b94b578b6e9b0045b7609f3049e830ecb5295d57840085bc42e120b210b625555e10020889065882ac416121e36b4abc211c188e097b05bd9651c2e8e1fe530865795e18021edd3702820e4645e0a0304ac8e70452020a6706a0825ec2ee209c715805095e18020c8905088384412221fd706cb85e5c12620bfb0bfd825ec16f61f47053385d1c73823b730faa82b543df21fd90fdc55e5ec2f208571ce08386414ce41690fdc52e5eebba3870b9cbc241c160e75dd04bd87decb3ba0d6eb6cbc7e7415514d978f8e820a2eb2f164304865565e1b6e1f65222d5165e100208892f0b973ac11620cb105588345c166e0c7704bb85bdc1bee1ff70f8083624b92e1ec32a908365411ee737b0b21822dc194a09ed05845725e156e48970f829345ae92f1e4b06a5827cc3fe6095b0b5d858eca1d548978b6e823dc750e552111e08230c15860c3b049e9f85c7f7609f30511823743d160b2b0b558346c2d1a0d390fa682b3418066f530fa85345e185a737b1ac08299c3cce0d6704bd87dec2df60bfb058382bec70e26ceabf0bc5e747f755e178b8b878dc126e0e0f0b479fe6acc2f574b06ca5185e2dba1ed3300b82b7419ba54e93c0b827cc187608bb0bd182e8c3ca6095304d9837f43f7a7764bc0bc7b4c12b616bb0719836cc4fa26cb8b00bc7b4c10b6165b3bc2827cc1016095b0b5d878ecb30947e7ba1282002f7cf08890f6987994b2ba09aeb9f3c2bb4c80d53e7be85821bac7cf6de7145850f9e1b2a0c050502832badbcf174b04658332c13e61ff30505830ec16b60bbb21a35279e18020c891ce0859fc14ce1e6706b3825ec3ef616fb05fd82c1c15f617310f98837442fa22660b973c30046d421edcb173c5b741c460b7904bc824f43dd216b9108882762c9cf0e33049e8348c198609a2b473c36541456176b061d9751c13b140e784e987acc2d8616b304d18324c10460cf2b3b3c7fb4df35476786ea85e941b4a4d670bc785a3c109e1e8f0be69b59c3fda589ab6b3d216cf3b94d67ae759abec1b9a0bcd0be6835fce34e167f05af87e7ce14e56670b9c8251c12f60bfb170893b1c2ddd56678444822e4e4ce0a890678827b4173a7a7ab933c22241b2a1e49063882394ff4e7da704f4837a447220bd91308828ac1c560d1504f982fcc6592168b0b65974d2ff4f0d950f698e6241ac21ef30bf9827cc3fe60a8b056585dac13760d91041482d54113a645abed3c36542fb20e2b0495834ac17e61ff3040585eac11d60b4b3e4285e12e34f72273693822e42cfe0b5f0fcf830043dba60c5385392a9c2e6a1f35050682d4c1c194aa7844483224c49a0ac9049485f44ee4e1e490b98831c417f6097b06c39989c15da68fb2da38e622e14f174b0465827cc3fe60a2b0bf98dcec7312778cbb93c22241b2a0999317d8239419ca1e492cec8232c13e61ff3051585fcc73120bd8b693c30043dba0b5f249385cd43e6a0abf306287fb414194927a61385bbc1b2a0ae5317d87fb42cfe562704bd82fec82d5562786c39989e2efe70cd05ba85dd4163e0cd926a35c89e191209490b6487fb4938e6b4705af9309e3f3e16ef0400836543eca0ae920a395f1ce68e6e470515838ac878e09f305f987a2c2d162521066855f1e73120d610f7985fcc13e61ff30545832ac3e5609911ae850f1e11120a2b0695827cc1016174b04e582d2c3c9267470678835742e1149c7a1639db1c2e6216ef05af87e7c2cfe1fd12763d051c163d76c78f6e85fec3ff60b7b0fbd8261c1a4e0c99042187df4161962c7848a9a16a858f0851060087b743e620bfb0bfd87fec12f60b7b0fbd8299c130e174705d38349c6aa2177d0b4c87e0410420a2105869bda46b01674786ca8245419e2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8370bfb837743fba0bd30fe982dfc3f1e088906ca87ea4d14a0d83066d85b6c13e61ff30ba58296c13da642530fd5a8fe162e0d8f04479107aa47f0d950402830141c0a0d550fca829543caa0c2d341f9c0fc13de53df0f8f5a0fe153e53df0bf75c0fe89be5fdf27ef87bbca7be171eafefc265ca7be0b96a7efd9f7c2c9e53df04a759f7ed7be1fed06879377c161d6bdfa1ef82c7c2dde53df991787fb4a5bd43df8ff69d77c19de091f26efd4b7c645d75dfb76f835bc156e52df049c878e441ae09ed04ac835642ede72e734bc9e0bc16dd6edfa96f824e43c72322f070c83464831e1eb7040f8307c13da6c2ea96fc274c108e1647167993a3c12f60cfb0f899dfdaa9bf1ef10f3a859b289bf08890f6985994119e16df3df38287c3ede1fdf0b2f8c8bc111e1fed16798284c719209f118108216ab6bf0d952eaf94d3c100a0c0539cb8287cab3e1f6eaeafd6c7cfd3e499f282f9617c3fda5e5f0be78373ca2be465f352f95fbaa2bf0d95040283014e72e485eaf2fc7fb494be6a5f2bf79e97cc156465f8f6190d82f4bf0cbf056b9963ad4bf5c2f3e2f5297e1b2a080506029ce5c70e27c5f86009ab74c46e75fb0586834342e621fb505d083502b0bf0bcd0be6859fa90bf094f2acf8593aa0bf16dd0f69828f42c7a086306318298c2cc608370bfb837743fba0bd30fe982bfc179a1f8f3ccf83654100a0c05054f9ce5c2fde559faadc8c8bc6c427beebccfd92941b066c910b6d5267e1b2a1fa906aa82c5c3f1e441ebf4fc22241b2a1ed3060e828741c3a082f04ff87dfc3cfe0bcd0ff698a7ca53f1fa906c758a7e11ba085b062d8596c13e60bf304058346c1c361e3b278f827bcb46e0b0d0686832d410ea178d0fa68230c1446775ca78fc3654180a1ec314c090414a61e775cad8fc7fb4c46e7d0aa58fc5b741a6e17dd061e8373c2f9a65fb3d1b9c73cbf72725b042d8316c14b609f305f987fcc3d16174b0b55821ac13d6081b068d87c6c2d360bdb0b5d85a2c189616cb0bd587bac1c3609db059d87eec11160d4b0bf585b6ce9660d83305c95d5a883f0a8f05079053ab03f08010b6e9053c3c6a0d35059a879dc16020c810f9f82a3c2f9a615aabf7c33bc132e164f20a75efbe70e26d1aadf7c207413ae16f70617830fc3d7e0bff0ff683654171e1fa92b979b5bc11fe097f06ca947bc1c0a09ed24d5997eaa3df0d950442830b413da7a37392d997ec10b60c5b052d827cc17e61ff30ba58206c1c36088b06a5824ac111a70ef2e7582014180a089f06f7956e4c26e1fd1068685dd47f5970efabb791bacb46e6f8f36c2837bc10be46f93b1787d7aaedf0d950402830143caa0aa30b518227c1bde55432eee956e43fa240c50b705b5be1b2a6daf04bf9f6bc110a506f0402830143caa0aa3044f837bc645e08470b23825ec19f60de71c649e8dc10b60a5b04f987fcc3de61f1b0b4d8352c145a099d04f69d10cab9e1f5f064a8796490de0a130b49829b410ea282aa437c334c102625eea837d5084486e08c306518216c2cb63a551495827cc1016179d0f458346c2d36095b0b5d878ec990609ed38dc5f6be1b2a0e0533975b6be1b2a5ceb0ffc82014180a1f95052a8227c1bde322f0b23833ec1bce097f0b6e87b4c133a38c904f69e8dc98f2085b062d827cc17e616bb063d87eecfe5e1ea304918288c1c66093d0b8e821cc3d7a176306718e4f42da60cd3042f827542d260e192f2b5fcbe2dba552b04619a3f4a2b2093cab97c5f3412fd672fbd878c14c4c557b2f86ca87ea4b25e33510fae5ccbef80e40eaa997ce624d25e5d8f0f845f4be3da616bb1cf6914ea9a5f0e2305cc823e2aa5f1ee9066187ae28a5f0d950fd482c22b25f17f33cae5a4be18c22e70a497c2e641c462e513473584be3d3a1f5ca097c22242e9609cb36cb879229c5f0c952b175d8beb45e0888ab17c835c3cb2084719f683092b45f7637346e87922945f0e1906f28351451ae0938a117c322447964d4cae17c2f54972d6c2fbc178c1ecfd0617093ae487e748bf5782f84008222460f6085b062d8296c13e60bf30ff987bcc2e9609cb0b658352ca79e0cf10504834843c92704f06489365aa79f0801044482c243e820c710bc08792412426d96aae7c200413e2099d2ce0859b43e821e750bc05c73e11760cbb04f987fcc14b60add3f71833729d9f206905665db3e1b2a0b170fd482fb42d4a553727a79f53c2e060c831ca083374e1ba095b05ad85b8413e61ff33c9b8212c3c9608bb04dd85c243da6097106ce821b4f6ba0e32afa7da3f486c16f4f85819e4ea9e9f085b052d8596c13e61ff304058256c2d760cbb0f1d9d93aa69f1edf20eb58d3e1b2a1f651a705f53e2e16088b0645827cc3fe6080b04ad85aec2c760abb3b275a53e1b2a172534bc5c53e2dba436104de9b23a829f08f532c783734179a17cd2a275d93e2dba1ed321be8e50412a6424f07198384c3ce6093d0fde8268a849f16dd0f6987d8c1366093d06fe8268aa89f60ab1ce08799c3ef60b0704428e1c493cd704f840085e043de609f30b858792cbb816f8f871385c9c12f616fb0f3d8299c3c8e78dcadc7c200411120b5b0fad87fcc141608cb06059563abb1f0801044487bcc2e96558faf2385e02cb1f16432a1b982acb61e0aed2f47827b451de737b04c75063e16b21759174657a3e3d8608c3394753a3e3dba08470b23825ec19f60a6706f385af42fc667e4b947c7bb413da1e37068785c14c5d66c8f8b6e890dc545e099d042d8596c52560ca304f98202c2dfa1efd1a6987a2c1a361f1b0b4d8256c2d761e3b05169320c16d97b0f98298d34ab61f66b73a3b997dc861e6e0ea987c5b74137a5e0ea187c5b743da60dd30b8e82b0c46da0add20828a3bc10b60c5b04f982fcc1036095b070d82234127a5e0f85de85e32dc1f0801060087b4c13a64013042d8596c13e6080b0f7987c6c2d3616bb0f1d828b41c661fed0b3995d5c9bee0b0f356e988dc1a0a7bf70bc082d041a8209590f1c8211c2c8e097b067d9dfde2fce) (ReplayFast.packedGroup 6 0xbf30ff985a6c12b60bdb0b5d85eac14b6163b12e8ad804dbf60ab705e69345c11ed9b21b99782f349ace088312e88256c1ab6175b0fad827cc17e6080b05058792c1bd61e9b054d8302cd25e097505168e624dab65b8f0f84654862dba1ed306318298c106e0cdf04f887fb416fe17cd2bb89b594133a0b0339bd82bfba2431697045b879bc2d5e1eaf571087fb5958240eb0581b5b04b455ae2186ca87e5414aa43e70fd787fb49a2e17cd04379e0bc83f58621ae3fa2b04175e0c4f0b4b822dc135e1e6f0ff68365524421fa90487648861b2acac17b60a9b043ff208050fca8295487ce0aaf0fd78243c13da0801060087b749a2e086f183d8216c18b60a5b04f982fcc3fe61ef30ba587c6c2d36095b0b5d831ec2d960e1b06a5828b5bb8235812e7d9ab74133a7f2f2a6f85e0416820d4143e08e1c55c02170706f185f8cb6e187c184008388413a2178104988344527825de30fa0914bc9b2e0af1206b64f062dba1ed305118248c127a0e330f5a885a3bb830c0104448322414ce1e6706b3825ec3ef616fb05fd87c1c3f8e0b07040b82bec70e235a160e0835041c4209d10498896cc1a220ac9049487924bb1e4d96e0e0c322413a61f91049882f449fd20ac90b5987f941ae27e58fb60c36543caaa6c0eb60c20c4e6f6506f043769b06121e09ed207582c0cc46e1faf38a7821bc185a53e6e560c5f343f5d8ac186ca85b743da60a057860828f42c7a0c630531828cc106e17f7566085f3416fdacc18ff6b2304daca0b03265287e3ce6f60aff1c648216c14b609f30ff987bcc1a9609ed321294cbb91830d954460c7ea43f1df0c186caae005f502d44157a087ea4111e0b170547afd063d1e1e371458948acc7cdaf418400822252482ea4171a0836042f121fed0bbbb4d05d682749722cb878dc3ec27388f5a0c974412b609f30f25878dc13da5556e9a0c216cddfe452af1a0c20041112d9410f4087f84182209970ff68235c3e0a4d17056b90d8411860ac325ab8220c4ba20ca329e48356c2f3a4eceeca0c20042dbaee41049a834d419de1fed48a087cfba28309ed32fd645063e0a4d17065f90d8415867d2f04f98216c71920a8ef720f74041a1e67670f82bd906160625d104ad82d6c13e61ff3042d8232c137673e70f47890dcc5d5ea41852b821dc2dbe35370bb5827cccc16088ec920c3654194a0a8f058b878dc111e9c410581b10033883cc4133b3ab106eb0e25d0e620c2bb4bc2e25d11a68b7803a883080106ca85b7417021e6904b4835a43e2e0d370467834041102164f4740b4104194a0a0ee820c283de9020b03041887c1411120d950f6987fb4e6f65a2b3afd85f3c86c20ac328228328c10b60c5b052d8796c74aa09f305f987fcc141616730bce87a2c2e9616ab068d87c6c2d360c7b0b65824ac15d66f53051687b6413dac981054487c743ea26c010b6682635f3020b9506b99365c14121e6cfcc0c22241b2a0b5504798272418da7c20e4c0c222419120d950f24824a43e2a64250578904bc14260a511c45830d46b420931060b82144d3818e8186ca87ea410d20955145885d2c13e6170b05158e75bf503080106ca85b7549021e6904b487c5c1a6e08cf6e4085ea410d21655145885d2c13e60a8b0655921e3b9030a0f06ca832943fdab4810581bd20613dae480da40dcdec1b9e465f0be779206cf2a09d8d240c36555402a5010fd4a220414ae08770b6f8d4dc57a2660ac440c7fb410029f0106c0a0204e6f608f7232f85ddb01030b0304f69555ce92e1776cf80c200411120d955e8087a042fc21fe10408830451c02a8012a9782e5c160ac30105818d60414ce1e6704bd87dec17f60b071c389346c15ae785b25ab70c06e6f65a2b232f82b5b7a039d016e80d291cb9d59d01840085b743c6a0935069a82cd416020c8104f69856c3e7da501844782a3c76e29a014700878dc3fda0b1714589785c1606088312e88256c16b609f30ff98286c18761f2b04dda5003bc03737b04c789cec3d1dae01861a9467470e18e018655b18041555b6018400822241b2a0cb10b589565b8c0309f305f98256c2d760a3b12b8668061196622b17986a8061b2a0955065282a3c3c6e0b1704478edc4cece0b0304418974412b60b5b04f987fcc19560a1b061d87cac13761fed4a00dcdec131e303b0f4771006162e1e37054799d9b70030dcd05e685f3411ae49fed400c36543da65fff04ad8356c16b609f305f987fcc19561eab04dd9eefabfff0d950f6989744fbfe0b950b8a98ffc2d860cc3071994f243d763761269758ffe1372322137bf5f7fe2dba492f049e954bc19560aab04f982fcc2d761f6b051d9e3fa93ff76ff277f5c7fe2ed608eb04f987fcc12b625d12c975bbfe524225d0a77fd6c7c2cfd76ff85818d60414ce16670f338359c12f60b7b0fbd85bec17f60e1705838205c15f635a106e787cfc17be1777307f5e3fe1b2a16dd0f6982d54925e16e53273583fe3d1e0d950fd4832949efd6f7fb1738268a9eff38713df7827b4b25e1ff30465823ac14b6163b04dd85bbcacfe467f06ca9d5fc16aa0a1538bf5d5fe11120d950f6985b9415ca0e330f2482174b2f5717f8444836543da60b150b8a879241c66089d30979039aacff0b5f2d3f919fe2cfe4d1b058f569fe11120d950f6998bec1c2a16e505728ca24acf55c7f86ca87b5c15ee082f0b5f827fc18de0a05303f85f343cfd487fbd9787d7469a225d0b03fc3654a53e3e41042d827cccc160d8ebbdfc5b643f4a16432df79aefaf77f31ed3c2d838cad77f08850444836543da65b5f06e6948fc3fda4b3f351f87ea49d7e0a1d070e820bc3cfe3e41042d827cc1a360c2d0fbf90d84a37208c33bae53afe10020889265f85f843fc20c1106248235c13da6f57215f8e324d97d42bf842d827ccd8026cbf861682b5a997f08010b6e9075c13da4b1f296f9963c3c6a0935069a82cd43cee0b01064082f74107a1f3f37a79607ccbf660b92bf79facc645e091ea59fc5b743da60a3d0b1e8218c18c60a630b31830cc1466)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d185eab55438da30d950b1a82d5c12ee1ecf0f6f826fc18feb2d106aa9efedea21b2d1ee689efedf22192d184f6a1183c5a31669044b82cdc159e4d8747288383bb9a30c0106ca87b743ff2080506028281509a217690fb4823a4152e1f3764f06134618020c8964688790416920c0f42a8832db91a390d10f2b87b7c1a7eae5104d764347f0a2c0d1512882ebb81a30c010644bed442c820be10508838441a2e16370f4b85e5c1b2e1fa50b8ba2a451ca2164306e69b7f3f6a3eb5105ab830dd5ca21696f5a8c2e4da6a21fa513e7822dd9582ba50e9a8c7b753aa20abd0ffb825bda8a20aed76f085f342efd9d51faa8825dc117e17cd472885a3beaa3d55170a8829bbaaa38a91047abde850c41a551853b87bdd62a18551864485b65c2a208b10ba48245c2e6e0a770f7bb454562a38e51049b745462f9a1fcd5628785475ca208650b2b831dc199e0a3f7728a3944191dee518be685f7b5ca30b934548bde831ca30d955d28828154ca216cf04efb89434ca3dd010b1a8273c13dab590dd28e2a4411eab2510b1a85d5c1aee09cf04efa664364a3ec510b67827b568a1e25184f6bc84344a38a910b1a85d5c1aee09cf04ef821fd1f41ec5184f6a314358a30c894548915ab18a3b85176f0b804368a3ede17908751463dba09d304b1858dc3f4a164318397e1463e2ea860dc28c200411120d954548ade4415021e8105f08245c16ae09d7061b838042e0216894fc8828151f421696cfc8e2a451f2216973b67bde831f2316d94548b11836f2308010444836558b2216d90502bd4456b22dd91055887ac43c6e0ca52aab8792c1a9609f30ff985a6c12b60bdb0b5d8296c2c7625d136fd776471522732f05c985c5c109e093705c7a11836b238a910bab835dc3d7e087f7230716471522a9910b1a85d5c1aee9991843fa3e84175da991c548a8645dbc208b1068b825dc3fee8fa1045b68647ea22fe91068ba3843fd238a917a30a3a44116216f70ffb87e94cb1d8e91c808903ac172608315888997dc3eeda69186ca87ea41aaa0b170b478283c111e0d8f0707a2c4395230c2f4fd062a463dba09d3045e832f411660cb30beb87f5c1bee0bf70497858fc177e16ff0fff8e5c419120d95538887fe4100a0c0505028327c17de166f0fd28590c76bac09104238311c148e097b05bd87dec3e8e17470ffda5c4381230c0106448aec43c7209591326835043cf60d7b04bd82dec168e08c74b88e1c444282422ed388e2c4411eafb10c388c214495d9fb1185c985e3cb9d6ab1104f6b5843562309ed4f0872c463fe64f4ac588c36543f520a8f5fa08323dba220bd704fb87bfc2ffe8fa10537774462e2e0937042785e3c121e1fa5351f7d4461b2a16350fab825dc16ee0ddf7c8887ea42d1df911ec88827b42d1dd91185c9b58442db208f50418ac444b9d6168ed888c2c0d3c220dbf0bdf829fc2d1e1fed045f941bc930e0abecf08eb184cbee0d7f0bbf9defb1c2317172e75997dc19add611d308ab10411eac610d308d73add421c6118f4b825bc2f5e166f065b829bd08c1ea118b8b85a3c126e0b8f33b37c84612ae167706ef878fc2e7efc1106d79ccbc191dfc118fd2823d42c860c8f2e7587fb42fbe94112375957dc486e083eca08c389c2e4e613704bd85bec1c3e1e7b05338791c106208853122957dc11de0add0b8e9e7cb2023168f56307804618021edd04a085da43ed20a970f9b85b3c1c5e0d2f0457821043e7adde104428383cb9d60b03051c8211c2c8e097b067d85f9c1bce1fa51ad087fb46fe616d305e78274c1bc616b30b398224cbe9e6a470fe777786149eac4124a37b78618020d950f6e87fe4100a0c050502838143f2a0a550f2ab87842ed21f69047482a5c3e6e16cf64f0c38bc1a9e0a4f0f279a55c3f4a0838f0f0e8b842f5e168f047a87e942c8608bf68a08216c18b60a5b04f982fcc3fe61ef30ba5827ac3e36169b0bd58352c11126405051687fb43c923ff705ce82bc4dab640bb34a79573c8fcda2e186448274d6cc2a8e104b282d942cee1e3f0b9f836bc11de0e1f0fd2830042c863e3d35c98c8bc13a2084704bd879ec1a82091915306a3861726f461047aab1843f4a1edd04e98590d7ec20963060787fb460e5bf618600832251cc28d6104d8836c417620bf70b5b826dc9c5e4a2f1db987edc176e60ab3617833dc9a360c2d0fe8965ac13e2d141042d87fb4a5be623704f982c347ca21e39043585ed417721e99331b8284c7ae58d618f6e8274cef7e094305a182fbc193e26191dae8237c70e2694f06bf82005a282085b052d827cc3fe61ef304d5821ac1a9659c10fa085e041c425d571326832145c226c2f067f6398613ee1eff2df76d98618020c89050883844122208c9066487f5c2c6e1e970b8b85e5c1b2e08f5212b87b5417aa57970b218edcc16620c2d066b85b5cd85e0c570ff694b7c41adac618427824dc2f1e8fa0fa30c25bc2cde0cb70537a9183c8c38fa15230c23d588c30b934230e1884124a0dd505ea85e941b4aeda0d430c20042dba0b810b34879a412d20b69064b834dc2e6e0ccf0f67830bc125e9fa18b979f6a56f420c4f47d0c2e4def4308f53bdf6de861b2a16d90502b1e854f4317cd06e771e86141e0d95357d83295c9020b0345608375417aa0da50ba787fb41b2a09f12b75908ac2f9e65fb2fa78216c1a2a09f31feb7b6861b2ad9a106c78243c3f1e088f0f1b82a3c162e0a055cd0a16861062f64123b36e6862f9a1e8eecd0c22241b2a1ed340d0ada84183a0a1d0f6b82bdc2d7e09ff06378281490fd81a186ca8295c10ee16df049f826bc140a71ff1a9b63a869ace0b032b656da8610020d950b6ebb2843c6a0935069a82cd41aae1e770fdf82c0419020bdd041e82ebc12be0a0504f8b0a842f9a1f3ee150dbd3c3e7e65fb39f88216caeae4536f650c20c41002088906cab4484140a95216850a6c842fc208110fcb87fb411ae17cd69a08e32415ae737b268b82c0cc69e0996e850c200411120ab10f589555c3fda1e4b04a58352c13e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xfd3170f0837b564a1e731ee98b54c412ae16cf06ef82cfc2e7efd316598a15441b5dcb31f998a2cc6191ed530f998f54c410ca1657063b8333c13be0a3f059fb7403fa6317cd0befb54c3ba63d53104328595c199e16cf06ef828fc167e8b10ea98c36550a620a2f0f979451dc5a185318600a84c42c820be1068b8325c3cae0dd7051ba3b45c2628b11472885c5bc26317cd066b684c702620b776368604c62dba1ed37e18828f42c7a1fa304318318c18660a33041b85fdc101e0bff5118836551182aa31057f82dfc2f9ad6d136b26a8c6179a6d6505bf87e3c63deae5145489dbed25a1a23186ca828155ca21e6efe18c365598620a05476887bdc1bfeb6d0e618f3f442f9a1fcd0416a9e8411ae1e7f06ca9c72c17261f7705ef85dfc3e7eae51781885bdda0620b8ef818e2a44871a8460e818eb94412fe8a915368a1185aaa20aed0492837542f4a0da54750b2b039fa3a691047abc745d7a21ed7057b87bdc2d7e0dff1f208363d5ca20a5b6588831bbd7a3088959e883124162e09ed5c286cf461726aed161e8879dc2dbeeed0e1e8c36556ba20877069f8223d5ca209af33058329413e6176b1a9b6d74770a2a5d10ffba3944109da5d1c2e8827b43c6d85d1c548a3944171edd116aa8bde854da2092506eaa1683e3a308010b6ea2a4417021e6904b482da43e2e0d370b9b8233c105eca90f768e3944151daed184588245d4aa18ed186ca83555b9a1b6d1d728831bbada30b030ff6a2a44e6f5) (ReplayFast.packedGroup 1 0x1b2ad53104328595c18ee0ccf0b678277c147e0b3f739887fe4100a0c050502838141aaa1f95052a879551662))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124)) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [84, 87, 97, 106, 113, 128, 136, 145, 152, 193, 201, 204, 213, 249] := by
    by_contra hno
    have : (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 84 : Nat) ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 204 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h84, h87, h97, h106, h113, h128, h136, h145, h152, h193, h201, h204, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R2.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b42 b43 b48 b53 b56 b64 b68 b72 b76 b96 b100 b102 b106 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof)
